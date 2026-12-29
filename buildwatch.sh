#!/bin/zsh
# usage: buildwatch.sh <build dir> <module> <log>
cd "$1" || exit 2
lake build "+$2" > "$3" 2>&1 &
LP=$!
echo "lake pid $LP" >> "$3.watch"
while kill -0 $LP 2>/dev/null; do
  # per-module setup files (~8 MB each) are read only when lean starts; drop them after a minute
  find .lake/build/ir -name '*.setup.json' -mmin +1 -delete 2>/dev/null
  free=$(df -g / | awk 'NR==2{print $4}')
  if [ "$free" -lt 4 ]; then echo "$(date) free=${free}G < 4G: stopping lake $LP" >> "$3.watch"; pkill -TERM -P $LP; kill -TERM $LP; break; fi
  sleep 20
done
wait $LP; rc=$?
find .lake/build/ir -name '*.setup.json' -delete 2>/dev/null
echo "$(date) lake exit $rc, free $(df -g / | awk 'NR==2{print $4}')G" >> "$3.watch"
exit $rc
