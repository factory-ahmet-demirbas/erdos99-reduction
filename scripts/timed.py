#!/usr/bin/env python3
"""usage: timed.py <label> <cmd ...>   runs the command, prints wall time, CPU time and peak memory."""
import resource
import subprocess
import sys
import time

label = sys.argv[1]
t0 = time.time()
rc = subprocess.call(sys.argv[2:])
wall = time.time() - t0
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
print('TIMED %s exit=%d wall=%.0fs user=%.0fs sys=%.0fs peak_rss=%dMB' % (
    label, rc, wall, ru.ru_utime, ru.ru_stime, ru.ru_maxrss // 1024), flush=True)
sys.exit(rc)
