import RowLookup14
import RowKernel
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_14_2 : rowTest rowHeights14 14 2=true := by decide +kernel
end TriLower
