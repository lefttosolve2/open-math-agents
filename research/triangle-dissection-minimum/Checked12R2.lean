import RowLookup12
import RowKernel
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_12_2 : rowTest rowHeights12 12 2=true := by decide +kernel
end TriLower
