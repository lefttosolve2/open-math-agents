import OMAStatements.S_mo_225911
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open OMA.S_mo_225911 Finset Filter Topology
namespace WordBound
variable {d n m : ℕ}
lemma nn {ι : Type} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

-- Test the squared distance between the sum of the words and a scaled handle.
lemma orthogonal {ι α : Type} [Fintype ι] (C : Finset α) (v : α → ι → ℝ) (h : ι → ℝ)
    (Q : ℝ) (pos : 0 < Q) (one : ∀ i, v i ⬝ᵥ h = 1)
    (diag : ∀ i, v i ⬝ᵥ v i ≤ Q)
    (off : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → v i ⬝ᵥ v j = 0) :
    (C.card : ℝ) ≤ Q * (h ⬝ᵥ h) := by
  classical
  let s := ∑ i ∈ C, v i
  have a : s ⬝ᵥ h = C.card := by simp [s, sum_dotProduct, one]
  have b : s ⬝ᵥ s ≤ C.card * Q := by
    rw [show s = ∑ i ∈ C, v i from rfl, sum_dotProduct, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    rw [dotProduct_sum, sum_eq_single_of_mem i hi (fun j hj hji => off i hi j hj (Ne.symm hji))]
    exact diag i
  have l := nn (s - Q • h)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm h s, a] at l
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [b,l]

noncomputable def word (v : Fin m → Fin d → ℝ) (z : Fin m → Fin d) : ℝ :=
  ∏ i, v i (z i)

lemma dot_word (v w : Fin m → Fin d → ℝ) :
    word v ⬝ᵥ word w = ∏ i, v i ⬝ᵥ w i := by
  classical
  simp only [dotProduct, word, Fintype.prod_sum, prod_mul_distrib]


lemma tensor (w : Fin n → Fin n → ℝ) (u : Fin n → Fin d → ℝ) (q : ℝ) (hq : 0 < q)
    (hw : ∀ i j, i ≠ j → w i j = 0 → u i ⬝ᵥ u j = 0)
    (h : Fin d → ℝ) (hh : Admissible u q h) : Bound w (q * (h ⬝ᵥ h)) := by
  intro m C hc
  let v (i : Fin n) := (u i ⬝ᵥ h)⁻¹ • u i
  have one (i) : v i ⬝ᵥ h = 1 := by
    simp only [v, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (hh i).1.ne']
  have diag (i) : v i ⬝ᵥ v i ≤ q := by
    have p := (hh i).1
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [inv_mul_le_iff₀ p, inv_mul_le_iff₀ p]
    nlinarith only [(hh i).2]
  let H := word (fun _ : Fin m => h)
  have e : H ⬝ᵥ H = (h ⬝ᵥ h)^m := by simp [H, dot_word]
  rw [mul_pow, ← e]
  apply orthogonal C (fun x => word (fun j => v (x j))) H (q^m) (by positivity)
  · intro x
    simp [H, dot_word, one]
  · intro x
    rw [dot_word]
    exact (prod_le_prod (fun i _ => nn (v (x i))) (fun i _ => diag (x i))).trans_eq (by simp)
  · intro x hx y hy hxy
    obtain ⟨i,hi,hz⟩ := hc x hx y hy hxy
    rw [dot_word]
    apply prod_eq_zero (mem_univ i)
    simp [v, smul_dotProduct, dotProduct_smul, hw _ _ hi hz]

lemma improve (u : Fin n → Fin d → ℝ) (q : ℝ) (hq : 0 < q) (hd : ∀ i, u i ⬝ᵥ u i ≤ q)
    (H : Fin d → ℝ) (hh : ∀ i, u i ⬝ᵥ H = 1) :
    (∃ h, Admissible u q h ∧ h ⬝ᵥ h < H ⬝ᵥ H) ↔
    ∃ v : Fin d → ℝ, 0 < H ⬝ᵥ v ∧ ∀ i, u i ⬝ᵥ u i = q → u i ⬝ᵥ v ≤ 0 := by
  constructor
  · rintro ⟨h,h1,h2⟩
    refine ⟨H-h,?_,?_⟩
    · have z := nn (H-h)
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm h H] at z
      rw [dotProduct_sub]
      linarith
    · intro i hi
      have hi' := (h1 i).2
      rw [hi] at hi'
      have he := le_of_mul_le_mul_left (show q*1 ≤ q * (u i ⬝ᵥ h)^2 by simpa using hi') hq
      rw [dotProduct_sub, hh]
      nlinarith [(h1 i).1]
  · rintro ⟨v,hv,active⟩
    have ok : ∀ᶠ t : ℝ in 𝓝[>] 0, Admissible u q (H - t • v) := by
      unfold Admissible
      apply eventually_all.mpr
      intro i
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hh]
      rcases (hd i).eq_or_lt with h | h
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := ht
        have hp := mul_nonpos_of_nonneg_of_nonpos ht'.le (active i h)
        exact ⟨by linarith, h.le.trans (le_mul_of_one_le_right hq.le (by nlinarith))⟩
      · have c : ContinuousAt (fun t : ℝ => 1 - t * (u i ⬝ᵥ v)) 0 :=
          continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
        apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
        apply Filter.Eventually.and
        · exact continuousAt_const.eventually_lt c (by simp)
        · have hi : ∀ᶠ t : ℝ in 𝓝 0, u i ⬝ᵥ u i < q * (1 - t * (u i ⬝ᵥ v))^2 :=
            continuousAt_const.eventually_lt (continuousAt_const.mul (c.pow 2)) (by simpa using h)
          exact hi.mono fun _ hx => hx.le
    have dec : ∀ᶠ t : ℝ in 𝓝[>] 0, t*(v ⬝ᵥ v) < 2*(H ⬝ᵥ v) := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simp [hv])
    obtain ⟨t,ho,ht,ht'⟩ := (ok.and (dec.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin))).exists
    refine ⟨_,ho,?_⟩
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v H]
    nlinarith only [mul_lt_mul_of_pos_left ht ht']
end WordBound
theorem OMA.solution : type_of% @OMA.S_mo_225911.main := by
  intro n d w u q _ _ gram hq hd _ H
  have row (i) : u i ⬝ᵥ H = 1 := by
    simp only [H, dotProduct_sum, gram, sum_add_distrib]
    simp
  have norm : H ⬝ᵥ H = n := by
    change (∑ i, u i) ⬝ᵥ H = n
    rw [sum_dotProduct]
    simp [row]
  have base : Admissible u q H := by
    intro i
    simpa only [row, one_pow, mul_one] using And.intro zero_lt_one (hd i)
  have all := WordBound.tensor w u q hq (by
    intro i j h e
    simp [gram, h, e])
  refine ⟨by simpa only [norm] using all H base, all, ?_⟩
  simp only [mul_lt_mul_iff_right₀ hq]
  exact norm ▸ WordBound.improve u q hq hd H row

