import OMAStatements.S_mo_362533
import Mathlib
open OMA.S_mo_362533
private theorem conjHits {n} (H : Subgroup (G n)) (a g : G n) : hits H (a*g*a⁻¹) = hits H g := by
  classical
  unfold hits
  apply Fintype.sum_equiv (Equiv.mulRight a)
  intro x
  simp [mul_assoc]
private theorem classval {n} (H : Subgroup (G n)) (g : G n) : hits H g = (n.factorial : ℚ) / (cls (ConjClasses.mk g)).card * meet H (ConjClasses.mk g) := by
  classical
  let c := ConjClasses.mk g
  have hm : g ∈ cls c := by simp [cls,c]
  have hp : (0 : ℚ) < (cls c).card := by exact_mod_cast Finset.card_pos.mpr ⟨g,hm⟩
  have hi (b) (hb : b ∈ cls c) : hits H b = hits H g := by
    have he : ConjClasses.mk g = ConjClasses.mk b := by simpa [cls,c,eq_comm] using hb
    obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
    rw [← ha, conjHits]
  have hs (x : G n) : (∑ b ∈ cls c, (if x*b*x⁻¹ ∈ H then 1 else 0 : ℚ)) = meet H c := by
    unfold meet
    rw [← Finset.sum_boole]
    apply Finset.sum_bij' (fun b _ => x*b*x⁻¹) (fun b _ => x⁻¹*b*x)
    · intro b hb
      have h : ConjClasses.mk b = ConjClasses.mk (x*b*x⁻¹) := ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x,rfl⟩)
      simpa [cls, ← h] using hb
    · intro b hb
      have h : ConjClasses.mk b = ConjClasses.mk (x⁻¹*b*x) := ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x⁻¹,by simp⟩)
      simpa [cls, ← h] using hb
    · intro b hb; simp [mul_assoc]
    · intro b hb; simp [mul_assoc]
    · intro b hb; rfl
  have he : (cls c).card * hits H g = (n.factorial : ℚ) * meet H c := calc
    _ = ∑ b ∈ cls c, hits H b := by rw [Finset.sum_congr rfl hi]; simp
    _ = _ := by unfold hits; rw [Finset.sum_comm]; simp [hs, G, Fintype.card_perm]
  change hits H g = _ / ((cls c).card : ℚ) * meet H c
  field_simp at * <;> linarith
 theorem OMA.solution : type_of% @OMA.S_mo_362533.main := by
  classical
  intro n hn l ν
  let H := young l
  let K := young ν
  have hH : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hK : (Nat.card K : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  change _ * _ * ((∑ g, indOne H g * indOne K g) / _) = _
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_fiberwise Finset.univ ConjClasses.mk]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ g ∈ cls c, _) = _
  by_cases he : (cls c).Nonempty
  · have hc : (0 : ℚ) < (cls c).card := by exact_mod_cast Finset.card_pos.mpr he
    have hf : (0 : ℚ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [Finset.sum_congr rfl (g := fun _ => (n.factorial : ℚ) / (cls c).card ^ 2 * meet H c * meet K c)]
    · simp only [Finset.sum_const, nsmul_eq_mul]; field_simp; ring
    · intro g hg
      have hg' : ConjClasses.mk g = c := by simpa [cls] using hg
      simp only [indOne,classval H g,classval K g,hg']
      change (Nat.card H : ℚ) * Nat.card K * _ = _
      grind
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]
