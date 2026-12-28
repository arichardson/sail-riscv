// Some implementations may not store the top bits of addresses. This function
// is called when an address is stored so that it can be modified accordingly.
let sys_invalid_addr_conversion : bool = config memory.translation.invalid_addr_conversion

// Test if an address is valid. convertInvalidAddrBits must do nothing if
// validAddr returns true, but it is allowed that some invalid addresses
// are not changed by the conversion.
// On RV64 this tracks the highest supported Sv{57,48,39} mode and is a no-op
// when only Bare is supported (and on RV32).
function validAddr(addr : xlenbits) -> bool = {
  if not(sys_invalid_addr_conversion) then return true;
  if xlen == 64 then {
    if      hartSupports(Ext_Sv57) then addr == sign_extend(addr[56 .. 0])
    else if hartSupports(Ext_Sv48) then addr == sign_extend(addr[47 .. 0])
    else if hartSupports(Ext_Sv39) then addr == sign_extend(addr[38 .. 0])
    else true
  } else true
}

function convertInvalidAddrBits(addr : xlenbits) -> xlenbits = {
  if not(sys_invalid_addr_conversion) | validAddr(addr) then return addr;
  if xlen == 64 then {
    if      hartSupports(Ext_Sv57) then replicate_bits(~(addr[56 .. 56]), 7)  @ addr[56 .. 0]
    else if hartSupports(Ext_Sv48) then replicate_bits(~(addr[47 .. 47]), 16) @ addr[47 .. 0]
    else if hartSupports(Ext_Sv39) then replicate_bits(~(addr[38 .. 38]), 25) @ addr[38 .. 0]
    else addr
  } else addr
}

// This is used to allow overloading by extensions that change the register
// type (e.g. CHERI).
overload convertInvalidAddr = {convertInvalidAddrBits}

// Test if every address in a range of addresses is valid.
// Since valid addresses form a single contiguous arc modulo 2^64 of length >= 2^39
// and the invalid complement has length >= 2^64 - 2^57 >> max_mem_access, checking
// both endpoints suffices.
function validAddrRange(addr : xlenbits, width: range(0, max_mem_access)) -> bool = {
  if width == 0 then true
  else validAddr(addr) & validAddr(addr + (width - 1))
}
