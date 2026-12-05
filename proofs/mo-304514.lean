import OMAStatements.S_mo_304514

namespace OMA.S_mo_304514.Pf

open OMA.S_mo_304514

lemma fiber_count_ne_zero {I J : Type} [Fintype I] [DecidableEq J] (q : I → J) (i : I) :
    (∑ k : I, if q k = q i then (1 : ℂ) else 0) ≠ 0 := by
  rw [Finset.sum_boole, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

lemma part1 {I J : Type} [Fintype I] [DecidableEq J] (q : I → J) (v : I → ℂ)
    (hv : invariantCartan q v) (i : I) :
    orbitCartan q v (q i) = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * v i := by
  unfold orbitCartan
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [one_mul]; exact hv k i h
  · rw [zero_mul]

lemma key {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (q : I → J) (b : J → ℂ)
    (v : I → ℂ) : evalWeight b (orbitCartan q v) = evalWeight (b ∘ q) v := by
  unfold evalWeight orbitCartan
  simp only [Finset.mul_sum, Function.comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (q i)]
  · simp
  · intro j _ hj
    rw [if_neg (Ne.symm hj), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma uniq {I J : Type} [Fintype I] [DecidableEq J] (q : I → J) (a c : I → ℂ)
    (ha : invariantCartan q a) (hc : invariantCartan q c)
    (h : ∀ v : I → ℂ, invariantCartan q v → evalWeight a v = evalWeight c v) : a = c := by
  funext i
  have hv : invariantCartan q (fun k => if q k = q i then (1 : ℂ) else 0) := by
    intro k l hkl
    simp only [hkl]
  have e := h _ hv
  unfold evalWeight at e
  have e1 : ∀ x : I → ℂ, invariantCartan q x →
      (∑ k : I, x k * (if q k = q i then (1 : ℂ) else 0))
        = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * x i := by
    intro x hx
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [mul_one, one_mul]; exact hx k i hk
    · rw [mul_zero, zero_mul]
  rw [e1 a ha, e1 c hc] at e
  exact mul_left_cancel₀ (fiber_count_ne_zero q i) e

end OMA.S_mo_304514.Pf

open OMA.S_mo_304514 OMA.S_mo_304514.Pf
theorem OMA.solution : type_of% @OMA.S_mo_304514.main := by
  intro I J _ _ _ q hq
  refine ⟨fun v hv i => part1 q v hv i, ?_, ?_, ?_, ?_⟩
  · intro w
    refine ⟨fun i => w (q i) / (∑ k : I, if q k = q i then (1 : ℂ) else 0), ⟨?_, ?_⟩, ?_⟩
    · intro i k hik
      simp only [hik]
    · funext j
      obtain ⟨i, rfl⟩ := hq j
      rw [part1 q _ (by intro i k hik; simp only [hik]) i]
      field_simp [fiber_count_ne_zero q i]
    · rintro v ⟨hv, hvw⟩
      funext i
      have h1 := part1 q v hv i
      rw [hvw] at h1
      rw [h1]
      field_simp [fiber_count_ne_zero q i]
  · intro b d
    refine ⟨b ∘ q, ⟨?_, ?_⟩, ?_⟩
    · intro i k hik
      simp only [Function.comp, hik]
    · intro v _ t
      rw [key]
    · rintro a ⟨ha, hav⟩
      refine uniq q a (b ∘ q) ha (by intro i k hik; simp only [Function.comp, hik]) ?_
      intro v hv
      have := hav v hv 0
      rw [key] at this
      simpa using this
  · intro b
    constructor
    · intro h j
      obtain ⟨i, rfl⟩ := hq j
      exact h i
    · intro h i
      exact h (q i)
  · intro a ha
    constructor
    · intro hinv
      refine ⟨fun j => a (Function.surjInv hq j), ⟨?_, ?_⟩, ?_⟩
      · intro j
        exact ha _
      · funext i
        simp only [Function.comp]
        exact hinv i _ (Function.surjInv_eq hq (q i)).symm
      · rintro b' ⟨_, hb'⟩
        funext j
        rw [hb']
        simp only [Function.comp]
        rw [Function.surjInv_eq hq j]
    · rintro ⟨b, ⟨_, hb⟩, _⟩
      intro i k hik
      rw [hb]
      simp only [Function.comp, hik]

