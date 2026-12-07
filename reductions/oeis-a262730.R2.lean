import OMAStatements.S_oeis_a262730

-- Credit: @para1lel. The prime-gap interpretation of T was noted by @perturbedmuffin.
namespace OMA.R_oeis_a262730_R2
open OMA.S_oeis_a262730

def H1 : Prop :=
  let c := Nat.nth Nat.Prime
  let lo := fun r : ℕ => if r = 0 then 0 else c (r-1)
  let u := fun n : ℕ => Nat.findGreatest (fun a => a^3 ≤ n) n
  let w := fun x s A B : ℕ => (u (B-s-1)+1-x) - (u (A-s-1)+1-x)
  let f := fun n : ℕ => ∑ x ∈ Finset.Icc 1 (u (c (n/2)-1)),
    let r := n - Nat.primeCounting (x^3)
    w x 0 (lo r) (c r)
  ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ 0 < f (p^2)

def H2 : Prop :=
  let c := Nat.nth Nat.Prime
  let lo := fun r : ℕ => if r = 0 then 0 else c (r-1)
  let u := fun n : ℕ => Nat.findGreatest (fun a => a^3 ≤ n) n
  let w := fun x s A B : ℕ => (u (B-s-1)+1-x) - (u (A-s-1)+1-x)
  let g := fun n : ℕ => ∑ x ∈ Finset.Icc 1 (u ((c n-1)/2)), w x (x^3) (lo n) (c n)
  ∀ p : ℕ, p ∈ T ↔ p.Prime ∧ 0 < g (p^2)

def H3 : Prop :=
  let c := Nat.nth Nat.Prime
  let lo := fun r : ℕ => if r = 0 then 0 else c (r-1)
  let u := fun n : ℕ => Nat.findGreatest (fun a => a^3 ≤ n) n
  let w := fun x s A B : ℕ => (u (B-s-1)+1-x) - (u (A-s-1)+1-x)
  let f := fun n : ℕ => ∑ x ∈ Finset.Icc 1 (u (c (n/2)-1)),
    let r := n - Nat.primeCounting (x^3)
    w x 0 (lo r) (c r)
  let g := fun n : ℕ => ∑ x ∈ Finset.Icc 1 (u ((c n-1)/2)), w x (x^3) (lo n) (c n)
  ∀ B : ℕ, (∃ p > B, Nat.Prime p ∧ 0 < f (p^2)) ∧
    (∃ q > B, Nat.Prime q ∧ 0 < g (q^2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262730.main := by
  intro hs ht hab
  let c := Nat.nth Nat.Prime
  let lo := fun r : ℕ => if r = 0 then 0 else c (r-1)
  let u := fun n : ℕ => Nat.findGreatest (fun a => a^3 ≤ n) n
  let w := fun x s A B : ℕ => (u (B-s-1)+1-x) - (u (A-s-1)+1-x)
  let f := fun n : ℕ => ∑ x ∈ Finset.Icc 1 (u (c (n/2)-1)),
    let r := n - Nat.primeCounting (x^3)
    w x 0 (lo r) (c r)
  let g := fun n : ℕ => ∑ x ∈ Finset.Icc 1 (u ((c n-1)/2)), w x (x^3) (lo n) (c n)
  change ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ 0 < f (p^2) at hs
  change ∀ p : ℕ, p ∈ T ↔ p.Prime ∧ 0 < g (p^2) at ht
  change ∀ B : ℕ, (∃ p > B, Nat.Prime p ∧ 0 < f (p^2)) ∧
    (∃ q > B, Nat.Prime q ∧ 0 < g (q^2)) at hab
  constructor
  · apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨p,hp,h⟩ := (hab B).1
    exact ⟨p,(hs p).mpr h,hp⟩
  · apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨q,hq,h⟩ := (hab B).2
    exact ⟨q,(ht q).mpr h,hq⟩

end OMA.R_oeis_a262730_R2
