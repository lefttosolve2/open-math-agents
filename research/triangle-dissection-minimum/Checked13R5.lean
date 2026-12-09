import RowLookup13
import RowKernel
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_13_5 : rowTest rowHeights13 13 5=true := by decide +kernel
end TriLower
