import AxisCatalogueData
namespace TriLower

def certEdges (rows : List (List ℕ)) (q : List ℤ) : List (ℤ × ℤ) :=
  (List.range rows.length).flatMap fun i =>
    (rows[i]?.getD []).map fun j => (q[j]?.getD 0-q[i]?.getD 0,q[i]?.getD 0)

def sortedCertEdges (rows : List (List ℕ)) (q : List ℤ) : List (ℤ × ℤ) :=
  (certEdges rows q).insertionSort (fun a b => a.1 ≤ b.1)

def axisCertOK (n r : ℕ) (rows : List (List ℕ)) (q : List ℤ) : Bool :=
  let d := q[r+1]?.getD 0
  let p := sortedCertEdges rows q
  decide (q.length=r+2) && decide (q[0]?.getD 0=0) && decide (0<d) &&
    (List.range r).all (fun i => decide ((((rows[i+1]?.getD []).map
      (fun j => q[j]?.getD 0-q[i+1]?.getD 0)).sum)=0)) &&
    (!decide (q.Pairwise (· < ·)) || !decide ((p.map Prod.fst).Nodup) ||
      decide ((p.filter (fun a => 0<a.1)).length<7) ||
      decide ((p.filter (fun a => a.1<0)).length<4) ||
      decide (AxisRow.mk d.toNat (p.map Prod.fst) (p.map Prod.snd) ∈ axisCatalog n))
end TriLower
