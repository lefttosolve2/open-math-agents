import CodedFirst5
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch2 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3]] (-269) 9 restChoices5=true := by decide +kernel
end TriLower
