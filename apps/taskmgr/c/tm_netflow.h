// Per-process network bytes from the Windows kernel's network events (ETW).
// Windows only lets administrators open that stream, so start() fails otherwise.
#pragma once
#include <stdbool.h>
#include <stdint.h>

bool tm_netflow_start(void);
// Delivers buffered events before returning; totals stay readable afterwards.
void tm_netflow_stop(void);
bool tm_netflow_on(void);
// Bytes sent plus received by `pid` since start().
uint64_t tm_netflow_bytes(uint32_t pid);
