import RowAdmissible
namespace TriLower

def graphKey (inside : List (List ℕ)) : ℕ :=
  inside.foldl (fun x row => x*256+(row.map (fun j=>2^j)).sum) 0

def checkLeaf (lookup : ℕ → List ℤ) (n r : ℕ) (inside : List (List ℕ)) : Bool :=
  let s := inferredSource r inside
  let rows := s :: inside
  if s.length+rowEdgeCount inside != n || s.length<2 then true
  else if (List.range r).all (fun i => rowInCount rows (i+1) == (inside[i]?.getD []).length) then
    axisCertOK n r (s :: (inside++[[]])) (lookup (graphKey inside))
  else true

def searchRows (test : List (List ℕ) → Bool) (chosen : List (List ℕ)) (budget : ℕ) :
    List (List (List ℕ)) → Bool
  | [] => test chosen
  | choices :: rest => choices.all fun row =>
    if row.length + 2*rest.length ≤ budget then searchRows test (chosen++[row]) (budget-row.length) rest else true

def options (r : ℕ) := (List.range r).map (fun j => axisInnerChoices r (j+1))

def rowTest (lookup : ℕ → List ℤ) (n r : ℕ) : Bool :=
  searchRows (checkLeaf lookup n r) [] (n-2) (options r)

end TriLower
