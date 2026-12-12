import OMAReductions.R_oeis_a197988_R1
import Mathlib

-- Credit: @para1lel
/-! Count reflection-symmetric patches by stripping hexagonal rings and then the
first side containing a pentagon. The geometric classification and the one-, two-,
and three-pentagon cases are from Mapika's three-pentagon nanocone supplement,
`exact.md`, section “A reflection”. The five terms are disjoint free-parameter
forms of those cases, with weights 2, 2, 1, 1, 1. -/

namespace ConeReflection
open MulAction


theorem fixed_coset (H : Subgroup (Equiv.Perm (Fin 3))) (g x : (Equiv.Perm (Fin 3))) :
    (x : (Equiv.Perm (Fin 3)) ⧸ H) ∈ fixedBy ((Equiv.Perm (Fin 3)) ⧸ H) g ↔ x⁻¹*g*x ∈ H := by
  change g • (x : (Equiv.Perm (Fin 3)) ⧸ H) = x ↔ _
  rw [eq_comm, MulAction.Quotient.smul_mk, QuotientGroup.eq]
  simp [smul_eq_mul,mul_assoc]

set_option synthInstance.maxSize 4096 in
private theorem generated (H : Subgroup (Equiv.Perm (Fin 3))) (a b : (Equiv.Perm (Fin 3))) (ha : a ≠ 1) (haa : a*a=1)
    (hm : a ∈ H) (hc : b⁻¹*a*b ∈ H) : b ∈ H := by
  let word (a b : (Equiv.Perm (Fin 3))) := b⁻¹*a*b
  have table : ∀ a b : (Equiv.Perm (Fin 3)), a ≠ 1 → a*a=1 →
      b=1 ∨ b=a ∨ b=word a b ∨ b=a*word a b ∨ b=word a b*a ∨ b=a*word a b*a := by decide +kernel
  rcases table a b ha haa with h|h|h|h|h|h <;> rw [h]
  exacts [H.one_mem,hm,hc,H.mul_mem hm hc,H.mul_mem hc hm,H.mul_mem (H.mul_mem hm hc) hm]

theorem unique_fixed (H : Subgroup (Equiv.Perm (Fin 3))) (g : (Equiv.Perm (Fin 3))) (hg : g ≠ 1) (hgg : g*g=1) :
    Subsingleton (fixedBy ((Equiv.Perm (Fin 3)) ⧸ H) g) := by
  constructor
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  apply Subtype.ext
  induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
      apply QuotientGroup.eq.mpr
      apply generated H (x⁻¹*g*x) (x⁻¹*y)
      · intro he; apply hg; apply_fun (fun z => x*z*x⁻¹) at he; simpa [mul_assoc] using he
      · calc _ = x⁻¹*(g*g)*x := by group
             _ = 1 := by simp [hgg]
      · exact (fixed_coset H g x).mp hx
      · convert (fixed_coset H g y).mp hy using 1; group

theorem fixed_iff_reflection (H : Subgroup (Equiv.Perm (Fin 3))) (g : (Equiv.Perm (Fin 3))) (hg : g ≠ 1) (hgg : g*g=1) :
    Nonempty (fixedBy ((Equiv.Perm (Fin 3)) ⧸ H) g) ↔ ∃ a ∈ H, a ≠ 1 ∧ a*a=1 := by
  constructor
  · rintro ⟨x,hx⟩
    induction x using Quotient.inductionOn with | _ x =>
      refine ⟨x⁻¹*g*x,(fixed_coset H g x).mp hx,?_,?_⟩
      · intro he; apply hg; apply_fun (fun z => x*z*x⁻¹) at he; simpa [mul_assoc] using he
      · calc _ = x⁻¹*(g*g)*x := by group
             _ = 1 := by simp [hgg]
  · rintro ⟨a,ha,ha1,haa⟩
    have tab : ∀ g a : (Equiv.Perm (Fin 3)), g ≠ 1 → g*g=1 → a ≠ 1 → a*a=1 → ∃ x : (Equiv.Perm (Fin 3)), x⁻¹*g*x=a := by decide +kernel
    obtain ⟨x,hx⟩ := tab g a hg hgg ha1 haa
    exact ⟨(x : (Equiv.Perm (Fin 3)) ⧸ H),(fixed_coset H g x).mpr (hx ▸ ha)⟩

theorem fixed_count {C : Type*} (H : C → Subgroup (Equiv.Perm (Fin 3))) (g : (Equiv.Perm (Fin 3))) (hg : g ≠ 1) (hgg : g*g=1) :
    Nat.card (Σ c, fixedBy ((Equiv.Perm (Fin 3)) ⧸ H c) g) = Nat.card {c : C // ∃ a ∈ H c, a ≠ 1 ∧ a*a=1} := by
  classical
  let f (x : (Σ c, fixedBy ((Equiv.Perm (Fin 3)) ⧸ H c) g)) : {c : C // ∃ a ∈ H c, a ≠ 1 ∧ a*a=1} :=
    ⟨x.1,(fixed_iff_reflection (H x.1) g hg hgg).mp ⟨x.2⟩⟩
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · rintro ⟨c,x⟩ ⟨d,y⟩ he
    obtain rfl : c=d := congrArg Subtype.val he
    have := unique_fixed (H c) g hg hgg
    rw [Subsingleton.elim x y]
  · rintro ⟨c,hc⟩
    obtain ⟨x⟩ := (fixed_iff_reflection (H c) g hg hgg).mpr hc
    exact ⟨⟨c,x⟩,rfl⟩
end ConeReflection
namespace ConeReflection
open PowerSeries

theorem first_difference (a r : ℕ → ℕ) (h0 : a 0 = 0)
    (h : ∀ n, r (n+1)+a n = a (n+1)) :
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (r n : ℚ)) =
    (PowerSeries.mk fun n : ℕ => (a n : ℚ)) * (1-X) := by
  rw [mul_sub, mul_one]
  ext n
  cases n with
  | zero => simp [h0]
  | succ n =>
    simp only [coeff_mk, Nat.succ_ne_zero, if_false, map_sub, coeff_succ_mul_X]
    have hh : (r (n+1) : ℚ)+(a n : ℚ)=a (n+1) := by exact_mod_cast h n
    linarith
end ConeReflection

namespace OMA.R_oeis_a197988_R1_H2_R1
open OMA.S_oeis_a197988 PowerSeries MulAction
open scoped Pointwise
noncomputable section

/-- The five strip families enumerate arbitrary symmetric fillings. The ones
with no rim pentagon are precisely the previous-size fillings plus a full ring. -/
def H1 : Prop :=
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let canonical (n : ℕ) := Nat.card {c : Classes (boundary n) // ∃ a ∈ symm n c, a ≠ 1 ∧ a*a=1}
  let C₃ (a b c s n : ℕ) := Nat.card {v : Fin 3 → ℕ // s+a*v 0+b*v 1+c*v 2=n}
  let C₂ (a b s n : ℕ) := Nat.card {v : Fin 2 → ℕ // s+a*v 0+b*v 1=n}
  let A (n : ℕ) := 2*C₃ 2 2 1 2 n + 2*C₃ 3 2 1 5 n + C₃ 1 1 3 1 n + C₃ 3 1 1 4 n + C₂ 3 1 3 n
  ∀ n, canonical (n+1) + A n = A (n+1)

/-- Evaluate the five integer-parameter series and remove one hexagonal ring. -/
def H2 : Prop :=
  let C₃ (a b c s n : ℕ) := Nat.card {v : Fin 3 → ℕ // s+a*v 0+b*v 1+c*v 2=n}
  let C₂ (a b s n : ℕ) := Nat.card {v : Fin 2 → ℕ // s+a*v 0+b*v 1=n}
  let A (n : ℕ) := 2*C₃ 2 2 1 2 n + 2*C₃ 3 2 1 5 n + C₃ 1 1 3 1 n + C₃ 3 1 1 4 n + C₂ 3 1 3 n
  A 0=0 ∧ ((PowerSeries.mk fun n : ℕ => (A n : ℚ)) * (1-X)) * ((1-X)^2*(1+X)^2*(1+X+X^2)) = X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1)

theorem main : H1 → H2 → OMA.R_oeis_a197988_R1.H2 := by
  intro step stripSeries
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let canonical (n : ℕ) := Nat.card {c : Classes (boundary n) // ∃ a ∈ symm n c, a ≠ 1 ∧ a*a=1}
  let C₃ (a b c s n : ℕ) := Nat.card {v : Fin 3 → ℕ // s+a*v 0+b*v 1+c*v 2=n}
  let C₂ (a b s n : ℕ) := Nat.card {v : Fin 2 → ℕ // s+a*v 0+b*v 1=n}
  let A (n : ℕ) := 2*C₃ 2 2 1 2 n + 2*C₃ 3 2 1 5 n + C₃ 1 1 3 1 n + C₃ 3 1 1 4 n + C₂ 3 1 3 n
  change ∀ n, canonical (n+1) + A n = A (n+1) at step
  change A 0=0 ∧ _ at stripSeries
  refine ⟨canonical,?_,?_⟩
  · intro n _ g hg hgg
    exact ConeReflection.fixed_count (symm n) g hg hgg
  · rw [ConeReflection.first_difference A canonical stripSeries.1 step]
    exact stripSeries.2
end
end OMA.R_oeis_a197988_R1_H2_R1
