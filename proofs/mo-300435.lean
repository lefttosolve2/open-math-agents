import OMAStatements.S_mo_300435
import Mathlib

open IntermediateField ComplexConjugate

lemma mo300435_root (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z ^ n = 1) :
    ∃ j < n, z = OMA.S_mo_300435.rootAt n j := by
  have : NeZero n := ⟨hn.ne'⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact zero_ne_one hz
  obtain ⟨j, hj, hj'⟩ := (Complex.mem_rootsOfUnity n (Units.mk0 z hz0)).1 (by
    rw [mem_rootsOfUnity, Units.ext_iff]
    simp [hz])
  exact ⟨j, hj, by rw [OMA.S_mo_300435.rootAt]; simpa using hj'.symm⟩

lemma mo300435_conj (n : ℕ) (hn : 0 < n) (x : ℂ) (hx : x ^ n = 1) : conj x = x ^ (n - 1) := by
  have hnorm : ‖x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hx hn.ne'
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm
  have h1 : conj x * x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  have h2 : x ^ (n - 1) * x = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hn, hx]
  exact mul_right_cancel₀ hx0 (h1.trans h2.symm)

lemma mo300435_re (n k j : ℕ) (a : ℕ → ℚ) :
    (∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * OMA.S_mo_300435.rootAt n j ^ i).re =
      OMA.S_mo_300435.cosineSum n k j a := by
  rw [Complex.re_sum, OMA.S_mo_300435.cosineSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (a i : ℂ) = ((a i : ℝ) : ℂ) := by simp
  have e2 : OMA.S_mo_300435.rootAt n j ^ i =
      Complex.exp (((2 * Real.pi * (j : ℝ) * i / n : ℝ) : ℂ) * Complex.I) := by
    rw [OMA.S_mo_300435.rootAt, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem OMA.solution : type_of% @OMA.S_mo_300435.main := by
  intro n k hn _ ζ hζ a σ α hα
  set g := OMA.S_mo_300435.generator ζ with hg
  let A : ℚ⟮ζ⟯ → ℚ⟮ζ⟯ := fun x => ∑ i ∈ Finset.Icc 1 k, (a i : ℚ⟮ζ⟯) * x ^ i
  have hcoe : ∀ x : ℚ⟮ζ⟯, ((A x : ℚ⟮ζ⟯) : ℂ) = ∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * (x : ℂ) ^ i := by
    intro x
    simp [A]
  have hσA : ∀ x, σ (A x) = A (σ x) := by
    intro x
    simp [A, map_sum, map_mul, map_pow, map_ratCast]
  have hconjA : ∀ x : ℚ⟮ζ⟯, (x : ℂ) ^ n = 1 → conj ((A x : ℚ⟮ζ⟯) : ℂ) = ((A (x ^ (n - 1)) : ℚ⟮ζ⟯) : ℂ) := by
    intro x hx
    rw [hcoe, hcoe, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, mo300435_conj n hn _ hx, map_ratCast]
    push_cast
    rfl
  have hgζ : (g : ℂ) = ζ := rfl
  have hαA : α = A g := rfl
  have hgn : (g : ℂ) ^ n = 1 := by rw [hgζ, hζ]
  have hσgn : ((σ g : ℚ⟮ζ⟯) : ℂ) ^ n = 1 := by
    have : (σ g) ^ n = 1 := by
      rw [← map_pow]
      have : g ^ n = 1 := Subtype.ext (by simpa using hgn)
      rw [this, map_one]
    have := congrArg (fun y : ℚ⟮ζ⟯ => (y : ℂ)) this
    simpa using this
  -- α is fixed by conjugation
  have hreal : A (g ^ (n - 1)) = A g := by
    apply Subtype.ext
    have h1 := hconjA g hgn
    rw [← hαA, Complex.conj_eq_iff_im.2 hα] at h1
    rw [hαA] at h1
    exact h1.symm
  have hσreal : conj ((σ α : ℚ⟮ζ⟯) : ℂ) = ((σ α : ℚ⟮ζ⟯) : ℂ) := by
    have e : σ α = A (σ g) := by rw [hαA, hσA]
    rw [e, hconjA _ hσgn, ← map_pow, ← hσA, hreal, hσA]
  refine ⟨Complex.conj_eq_iff_im.1 hσreal, ?_⟩
  obtain ⟨j, hj, hjζ⟩ := mo300435_root n hn ζ hζ
  obtain ⟨j', hj', hj'σ⟩ := mo300435_root n hn _ hσgn
  refine ⟨j, hj, j', hj', hjζ, hj'σ, ?_, ?_⟩
  · rw [hαA, hcoe, hgζ, hjζ, mo300435_re]
  · have e : σ α = A (σ g) := by rw [hαA, hσA]
    rw [e, hcoe, hj'σ, mo300435_re]
