import OMAStatements.S_mo_304514
open OMA.S_mo_304514
namespace OMAAux_S_mo_304514

theorem main_aux :
    ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
      (q : I → J), Function.Surjective q →
    (∀ v : I → ℂ, invariantCartan q v → ∀ i : I,
      orbitCartan q v (q i) = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * v i) ∧
    (∀ w : J → ℂ, ∃! v : I → ℂ, invariantCartan q v ∧ orbitCartan q v = w) ∧
    (∀ (b : J → ℂ) (d : ℂ), ∃! a : I → ℂ,
      invariantCartan q a ∧
      ∀ (v : I → ℂ), invariantCartan q v → ∀ t : ℂ,
        evalWeight a v + d * t = evalWeight b (orbitCartan q v) + d * t) ∧
    (∀ b : J → ℂ, dominant (b ∘ q) ↔ dominant b) ∧
    (∀ a : I → ℂ, dominant a →
      (invariantCartan q a ↔ ∃! b : J → ℂ, dominant b ∧ a = b ∘ q))  := by
  intro I J _ _ _ q hq
  choose s hs using hq
  have hfib : ∀ (v : I → ℂ), invariantCartan q v → ∀ i,
      orbitCartan q v (q i) = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * v i := by
    intro v hv i
    unfold orbitCartan
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs with h
    · rw [one_mul, hv k i h]
    · rw [zero_mul]
  have hcard : ∀ j, (∑ k : I, if q k = j then (1 : ℂ) else 0) ≠ 0 := by
    intro j
    rw [Finset.sum_boole, Nat.cast_ne_zero, Finset.card_ne_zero]
    exact ⟨s j, by simp [hs j]⟩
  have hadj : ∀ (b : J → ℂ) (v : I → ℂ), evalWeight (b ∘ q) v = evalWeight b (orbitCartan q v) := by
    intro b v
    unfold evalWeight orbitCartan
    simp only [Finset.mul_sum, mul_ite, mul_zero, Function.comp_apply]
    rw [Finset.sum_comm]
    simp
  refine ⟨hfib, ?_, ?_, ?_, ?_⟩
  · intro w
    let v : I → ℂ := fun i => w (q i) / ∑ k : I, if q k = q i then (1 : ℂ) else 0
    have hv : invariantCartan q v := fun i k h => by simp only [v, h]
    refine ⟨v, ⟨hv, ?_⟩, ?_⟩
    · funext j
      obtain ⟨i, rfl⟩ : ∃ i, q i = j := ⟨s j, hs j⟩
      rw [hfib v hv i]
      exact mul_div_cancel₀ _ (hcard _)
    · rintro v' ⟨hv', h⟩
      funext i
      show v' i = w (q i) / ∑ k : I, if q k = q i then (1 : ℂ) else 0
      rw [eq_div_iff (hcard _), mul_comm, ← hfib v' hv' i, h]
  · intro b d
    have hbq : invariantCartan q (b ∘ q) := fun i k h => by simp [h]
    refine ⟨b ∘ q, ⟨hbq, fun v _ t => by rw [hadj]⟩, ?_⟩
    rintro a ⟨ha, h⟩
    have hv : invariantCartan q (fun i => star (a i - b (q i))) := fun i k hik => by
      simp only [ha i k hik, hik]
    have h1 := add_right_cancel (h _ hv 0)
    rw [← hadj] at h1
    have h2 : ∑ i, (a i - b (q i)) * star (a i - b (q i)) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      unfold evalWeight at h1
      simp only [Function.comp_apply] at h1
      rw [h1, sub_self]
    have h3 : ∀ i, (a i - b (q i)) = 0 := by
      have h4 : ∑ i, Complex.normSq (a i - b (q i)) = 0 := by
        have : ((∑ i, Complex.normSq (a i - b (q i)) : ℝ) : ℂ) = 0 := by
          rw [Complex.ofReal_sum, ← h2]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Complex.star_def, Complex.mul_conj]
        exact_mod_cast this
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp h4 i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp this
    funext i
    exact sub_eq_zero.mp (h3 i)
  · intro b
    constructor
    · intro h j
      obtain ⟨n, hn⟩ := h (s j)
      exact ⟨n, by rw [← hn, Function.comp_apply, hs j]⟩
    · intro h i
      exact h (q i)
  · intro a ha
    constructor
    · intro hinv
      refine ⟨a ∘ s, ⟨fun j => ha (s j), ?_⟩, ?_⟩
      · funext i
        exact hinv i (s (q i)) (hs (q i)).symm
      · rintro b ⟨_, rfl⟩
        funext j
        simp [hs j]
    · rintro ⟨b, ⟨_, rfl⟩, _⟩ i k h
      simp [h]
end OMAAux_S_mo_304514

theorem OMA.solution : type_of% @OMA.S_mo_304514.main := by exact @OMAAux_S_mo_304514.main_aux
