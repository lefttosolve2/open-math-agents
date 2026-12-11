import AxisCertCheck
namespace TriLower

def rowInCount (rows : List (List ℕ)) (j : ℕ) : ℕ :=
  rows.countP (fun row => row.contains j)

def rowEdgeCount (rows : List (List ℕ)) : ℕ := (rows.map List.length).sum

def inferredSource (r : ℕ) (inside : List (List ℕ)) : List ℕ :=
  ((List.range r).map (·+1)).filter fun j => rowInCount inside j < (inside[j-1]?.getD []).length

def axisInnerChoices (r i : ℕ) : List (List ℕ) :=
  (List.range (r+2)).sublists.filter fun row =>
    (!row.contains i) && row.any (· < i) && row.any (i < ·) &&
      (row.contains (r+1) == decide (i=r))

structure AdmittedRows (n r : ℕ) (inside : List (List ℕ)) : Prop where
  len : inside.length=r
  choices : ∀ i<r, (inside[i]?.getD []) ∈ axisInnerChoices r (i+1)
  degree : ∀ i<r, rowInCount (inferredSource r inside :: inside) (i+1)=(inside[i]?.getD []).length
  sourceTwo : 2≤(inferredSource r inside).length
  total : (inferredSource r inside).length + rowEdgeCount inside=n

end TriLower
