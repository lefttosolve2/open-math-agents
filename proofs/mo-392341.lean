import OMAStatements.S_mo_392341
import Mathlib

namespace OMA.X_mo_392341

lemma fwd (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x0 : Fin n → ℤ) (hx0 : ∀ i, (∑ j, A i j * x0 j) ≤ b i) (B : ℤ)
    (hB : ∀ (x : Fin n → ℤ), (∀ i, (∑ j, A i j * x j) ≤ b i) → ∀ j, |x j| ≤ B)
    (d : Fin n → ℤ) (hd : d ≠ 0) (hAd : ∀ i, (∑ j, A i j * d j) ≤ 0) : False := by
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  set T : ℤ := |B| + |x0 j| + 1 with hT
  have hTpos : 0 < T := by positivity
  have hfeas : ∀ i, (∑ k, A i k * (x0 k + T * d k)) ≤ b i := by
    intro i
    have e : (∑ k, A i k * (x0 k + T * d k)) = (∑ k, A i k * x0 k) + T * ∑ k, A i k * d k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    nlinarith [hx0 i, hAd i]
  have h1 := hB _ hfeas j
  have h2 := abs_add_le (x0 j + T * d j) (-x0 j)
  rw [show x0 j + T * d j + -x0 j = T * d j by ring, abs_neg, abs_mul, abs_of_pos hTpos] at h2
  have h3 : 1 ≤ |d j| := Int.one_le_abs hj
  have h4 : B ≤ |B| := le_abs_self B
  nlinarith

lemma bwd (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (h : ¬ ∃ B : ℤ, ∀ (x : Fin n → ℤ), (∀ i, (∑ j, A i j * x j) ≤ b i) → ∀ j, |x j| ≤ B) :
    ∃ d : Fin n → ℤ, d ≠ 0 ∧ ∀ i, (∑ j, A i j * d j) ≤ 0 := by
  set S : Set (Fin n → ℤ) := {x | ∀ i, (∑ j, A i j * x j) ≤ b i} with hS
  have hinf : S.Infinite := by
    intro hfin
    apply h
    refine ⟨∑ x ∈ hfin.toFinset, ∑ j, |x j|, fun x hx j => ?_⟩
    have hxm : x ∈ hfin.toFinset := hfin.mem_toFinset.2 hx
    calc |x j| ≤ ∑ k, |x k| :=
          Finset.single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ y ∈ hfin.toFinset, ∑ k, |y k| :=
          Finset.single_le_sum (f := fun y : Fin n → ℤ => ∑ k, |y k|)
            (fun y _ => Finset.sum_nonneg fun k _ => abs_nonneg _) hxm
  let e := hinf.natEmbedding
  let f : ℕ → (Fin m → ℕ) := fun t i => (b i - ∑ j, A i j * (e t : Fin n → ℤ) j).toNat
  obtain ⟨p, q, hpq, hle⟩ := (wellQuasiOrdered_le (α := Fin m → ℕ)) f
  refine ⟨(e q : Fin n → ℤ) - (e p : Fin n → ℤ), ?_, fun i => ?_⟩
  · intro h0
    have : (e q : Fin n → ℤ) = e p := sub_eq_zero.1 h0
    have := e.injective (Subtype.ext this)
    omega
  · have hp := (e p).2 i
    have hq := (e q).2 i
    have hi := hle i
    simp only [f] at hi
    have hi' : b i - ∑ j, A i j * (e p : Fin n → ℤ) j ≤ b i - ∑ j, A i j * (e q : Fin n → ℤ) j := by
      omega
    have e1 : (∑ j, A i j * ((e q : Fin n → ℤ) - (e p : Fin n → ℤ)) j) =
        (∑ j, A i j * (e q : Fin n → ℤ) j) - ∑ j, A i j * (e p : Fin n → ℤ) j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp [Pi.sub_apply]; ring
    rw [e1]
    linarith

end OMA.X_mo_392341

theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by
  refine ⟨fun m n A b ⟨x0, hx0⟩ => ⟨fun ⟨B, hB⟩ ⟨d, hd, hAd⟩ =>
    OMA.X_mo_392341.fwd m n A b x0 hx0 B hB d hd hAd, fun hnd => by_contra fun hb => hnd (OMA.X_mo_392341.bwd m n A b hb)⟩, ?_⟩
  intro B
  refine ⟨!![1; -1], ![|B| + 1, -(|B| + 1)], ![|B| + 1], fun y => ?_, ?_⟩
  · constructor
    · intro hy
      have h0 := hy 0
      have h1 := hy 1
      simp at h0 h1
      funext k
      fin_cases k
      simp
      linarith
    · rintro rfl i
      fin_cases i <;> simp
  · simp
    have := le_abs_self B
    rw [abs_of_pos (by positivity)]
    linarith
