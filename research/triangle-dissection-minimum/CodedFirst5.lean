import CodedFirstRow
import RowLookup14
namespace TriLower
private def firstChoices5 : List CodedInner := [⟨[0, 2],2,-14⟩, ⟨[0, 3],2,-254⟩, ⟨[0, 2, 3],3,-269⟩, ⟨[0, 4],2,-4094⟩, ⟨[0, 2, 4],3,-4109⟩, ⟨[0, 3, 4],3,-4349⟩, ⟨[0, 2, 3, 4],4,-4364⟩, ⟨[0, 5],2,-65534⟩, ⟨[0, 2, 5],3,-65549⟩, ⟨[0, 3, 5],3,-65789⟩, ⟨[0, 2, 3, 5],4,-65804⟩, ⟨[0, 4, 5],3,-69629⟩, ⟨[0, 2, 4, 5],4,-69644⟩, ⟨[0, 3, 4, 5],4,-69884⟩, ⟨[0, 2, 3, 4, 5],5,-69899⟩]
def restChoices5 : List (List CodedInner) := [
[⟨[0, 3],2,-224⟩, ⟨[1, 3],2,-225⟩, ⟨[0, 1, 3],3,-209⟩, ⟨[0, 4],2,-4064⟩, ⟨[1, 4],2,-4065⟩, ⟨[0, 1, 4],3,-4049⟩, ⟨[0, 3, 4],3,-4304⟩, ⟨[1, 3, 4],3,-4305⟩, ⟨[0, 1, 3, 4],4,-4289⟩, ⟨[0, 5],2,-65504⟩, ⟨[1, 5],2,-65505⟩, ⟨[0, 1, 5],3,-65489⟩, ⟨[0, 3, 5],3,-65744⟩, ⟨[1, 3, 5],3,-65745⟩, ⟨[0, 1, 3, 5],4,-65729⟩, ⟨[0, 4, 5],3,-69584⟩, ⟨[1, 4, 5],3,-69585⟩, ⟨[0, 1, 4, 5],4,-69569⟩, ⟨[0, 3, 4, 5],4,-69824⟩, ⟨[1, 3, 4, 5],4,-69825⟩, ⟨[0, 1, 3, 4, 5],5,-69809⟩],
[⟨[0, 4],2,-3584⟩, ⟨[1, 4],2,-3585⟩, ⟨[0, 1, 4],3,-3329⟩, ⟨[2, 4],2,-3600⟩, ⟨[0, 2, 4],3,-3344⟩, ⟨[1, 2, 4],3,-3345⟩, ⟨[0, 1, 2, 4],4,-3089⟩, ⟨[0, 5],2,-65024⟩, ⟨[1, 5],2,-65025⟩, ⟨[0, 1, 5],3,-64769⟩, ⟨[2, 5],2,-65040⟩, ⟨[0, 2, 5],3,-64784⟩, ⟨[1, 2, 5],3,-64785⟩, ⟨[0, 1, 2, 5],4,-64529⟩, ⟨[0, 4, 5],3,-68864⟩, ⟨[1, 4, 5],3,-68865⟩, ⟨[0, 1, 4, 5],4,-68609⟩, ⟨[2, 4, 5],3,-68880⟩, ⟨[0, 2, 4, 5],4,-68624⟩, ⟨[1, 2, 4, 5],4,-68625⟩, ⟨[0, 1, 2, 4, 5],5,-68369⟩],
[⟨[0, 5],2,-57344⟩, ⟨[1, 5],2,-57345⟩, ⟨[0, 1, 5],3,-53249⟩, ⟨[2, 5],2,-57360⟩, ⟨[0, 2, 5],3,-53264⟩, ⟨[1, 2, 5],3,-53265⟩, ⟨[0, 1, 2, 5],4,-49169⟩, ⟨[3, 5],2,-57600⟩, ⟨[0, 3, 5],3,-53504⟩, ⟨[1, 3, 5],3,-53505⟩, ⟨[0, 1, 3, 5],4,-49409⟩, ⟨[2, 3, 5],3,-53520⟩, ⟨[0, 2, 3, 5],4,-49424⟩, ⟨[1, 2, 3, 5],4,-49425⟩, ⟨[0, 1, 2, 3, 5],5,-45329⟩],
[⟨[0, 6],2,131072⟩, ⟨[1, 6],2,131071⟩, ⟨[0, 1, 6],3,196607⟩, ⟨[2, 6],2,131056⟩, ⟨[0, 2, 6],3,196592⟩, ⟨[1, 2, 6],3,196591⟩, ⟨[0, 1, 2, 6],4,262127⟩, ⟨[3, 6],2,130816⟩, ⟨[0, 3, 6],3,196352⟩, ⟨[1, 3, 6],3,196351⟩, ⟨[0, 1, 3, 6],4,261887⟩, ⟨[2, 3, 6],3,196336⟩, ⟨[0, 2, 3, 6],4,261872⟩, ⟨[1, 2, 3, 6],4,261871⟩, ⟨[0, 1, 2, 3, 6],5,327407⟩, ⟨[4, 6],2,126976⟩, ⟨[0, 4, 6],3,192512⟩, ⟨[1, 4, 6],3,192511⟩, ⟨[0, 1, 4, 6],4,258047⟩, ⟨[2, 4, 6],3,192496⟩, ⟨[0, 2, 4, 6],4,258032⟩, ⟨[1, 2, 4, 6],4,258031⟩, ⟨[0, 1, 2, 4, 6],5,323567⟩, ⟨[3, 4, 6],3,192256⟩, ⟨[0, 3, 4, 6],4,257792⟩, ⟨[1, 3, 4, 6],4,257791⟩, ⟨[0, 1, 3, 4, 6],5,323327⟩, ⟨[2, 3, 4, 6],4,257776⟩, ⟨[0, 2, 3, 4, 6],5,323312⟩, ⟨[1, 2, 3, 4, 6],5,323311⟩, ⟨[0, 1, 2, 3, 4, 6],6,388847⟩]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem options5Coded : codedOptions 5=firstChoices5::restChoices5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shardMask5 : verifySourceCodes 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem assembleCoded5
    (h0 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2]] (-14) 10 restChoices5=true)
    (h1 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3]] (-254) 10 restChoices5=true)
    (h2 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3]] (-269) 9 restChoices5=true)
    (h3 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 4]] (-4094) 10 restChoices5=true)
    (h4 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 4]] (-4109) 9 restChoices5=true)
    (h5 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3, 4]] (-4349) 9 restChoices5=true)
    (h6 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3, 4]] (-4364) 8 restChoices5=true)
    (h7 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 5]] (-65534) 10 restChoices5=true)
    (h8 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 5]] (-65549) 9 restChoices5=true)
    (h9 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3, 5]] (-65789) 9 restChoices5=true)
    (h10 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3, 5]] (-65804) 8 restChoices5=true)
    (h11 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 4, 5]] (-69629) 9 restChoices5=true)
    (h12 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 4, 5]] (-69644) 8 restChoices5=true)
    (h13 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3, 4, 5]] (-69884) 8 restChoices5=true) : codedRowTest rowHeights14 14 5=true := by
  rw [codedRowTest,options5Coded]
  apply codedRows_first
  intro c hc room
  have allowed : (firstChoices5.filter fun c => c.count+2*restChoices5.length≤12) = [⟨[0, 2],2,-14⟩, ⟨[0, 3],2,-254⟩, ⟨[0, 2, 3],3,-269⟩, ⟨[0, 4],2,-4094⟩, ⟨[0, 2, 4],3,-4109⟩, ⟨[0, 3, 4],3,-4349⟩, ⟨[0, 2, 3, 4],4,-4364⟩, ⟨[0, 5],2,-65534⟩, ⟨[0, 2, 5],3,-65549⟩, ⟨[0, 3, 5],3,-65789⟩, ⟨[0, 2, 3, 5],4,-65804⟩, ⟨[0, 4, 5],3,-69629⟩, ⟨[0, 2, 4, 5],4,-69644⟩, ⟨[0, 3, 4, 5],4,-69884⟩] := by decide +kernel
  have member : c ∈ firstChoices5.filter (fun x => x.count+2*restChoices5.length≤12) := List.mem_filter.mpr ⟨hc,decide_eq_true room⟩
  rw [allowed] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
end TriLower
