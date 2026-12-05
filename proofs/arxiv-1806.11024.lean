import OMAStatements.S_arxiv_1806_11024

/-!
Proof (Doğa Özden and Claude) of Proposition 2 of arXiv:1806.11024 (J. Elmer).

As in the paper: with `∆ = σ − 1`, the twisted Leibniz rule
`∆^n(fg) = Σ_{i+j=n} C(n,i) ∆^i(f) σ^i(∆^j(g))` (proved by induction using
`∆(fg) = ∆(f)σ(g) + f∆(g)`, `∆σ = σ∆` and `Finset.sum_antidiagonal_choose_succ_mul`).
With `d = wt f`, `e = wt g`: every term of `∆^{d+e−1}(fg)` vanishes, and `∆^{d+e−2}(fg)` reduces to
`C(d+e−2, d−1) ∆^{d−1}(f) σ^{d−1}(∆^{e−1}(g))`, which is nonzero because `d+e−2 < p` (so `p` does not
divide the binomial coefficient), `σ` is injective, `k[V]` is a domain, and `∆^{d−1}f ≠ 0`,
`∆^{e−1}g ≠ 0` (this is where `f, g ≠ 0` is used).
-/

namespace OMA.P1806_11024

open Finset in
theorem main_proof : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (m : ℕ)
    (σ : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k)
    (f g : MvPolynomial (Fin m) k) (d e : ℕ),
    f ≠ 0 → g ≠ 0 →
    IsLeast {i | 0 < i ∧ (fun h => σ h - h)^[i] f = 0} d →
    IsLeast {i | 0 < i ∧ (fun h => σ h - h)^[i] g = 0} e →
    d + e - 1 ≤ p →
    IsLeast {i | 0 < i ∧ (fun h => σ h - h)^[i] (f * g) = 0} (d + e - 1) := by
  intro p hp k _ _ m σ f g d e hf hg hd he hp'
  set D : (MvPolynomial (Fin m) k) → (MvPolynomial (Fin m) k) := fun h => σ h - h with hDdef
  -- basic facts
  have Dadd : ∀ n (x y : (MvPolynomial (Fin m) k)), D^[n] (x + y) = D^[n] x + D^[n] y := by
    intro n; induction n with
    | zero => intro x y; rfl
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [hDdef, map_add]; ring
  have Dzero : ∀ n, D^[n] (0 : (MvPolynomial (Fin m) k)) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [hDdef]
  have Dsum : ∀ n (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → (MvPolynomial (Fin m) k)), D^[n] (∑ x ∈ s, F x) = ∑ x ∈ s, D^[n] (F x) := by
    intro n s F
    induction s using Finset.cons_induction with
    | empty => simp [Dzero]
    | cons a s ha ih => rw [sum_cons, sum_cons, Dadd, ih]
  have Dnat : ∀ n (c : ℕ) (x : (MvPolynomial (Fin m) k)), D^[n] ((c : (MvPolynomial (Fin m) k)) * x) = (c : (MvPolynomial (Fin m) k)) * D^[n] x := by
    intro n; induction n with
    | zero => intro c x; rfl
    | succ n ih =>
      intro c x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [hDdef, map_mul, map_natCast]; ring
  have Dσ : ∀ n (x : (MvPolynomial (Fin m) k)), D^[n] (σ x) = σ (D^[n] x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [hDdef, map_sub]
  have Dmul : ∀ x y : (MvPolynomial (Fin m) k), D (x * y) = D x * σ y + x * D y := by
    intro x y; simp only [hDdef, map_mul]; ring
  -- Leibniz rule
  have leib : ∀ n (x y : (MvPolynomial (Fin m) k)), D^[n] (x * y) =
      ∑ ij ∈ antidiagonal n, ((n.choose ij.1 : ℕ) : (MvPolynomial (Fin m) k)) * (D^[ij.1] x * (⇑σ)^[ij.1] (D^[ij.2] y)) := by
    intro n; induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply, Dmul, Dadd, ih, ih, Finset.sum_antidiagonal_choose_succ_mul
        (fun i j => D^[i] x * (⇑σ)^[i] (D^[j] y)) n, add_comm]
      congr 1
      refine sum_congr rfl fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [Nat.choose_symm_of_eq_add hij.symm, Dσ, Function.iterate_succ_apply (⇑σ), Function.iterate_succ_apply D]
  -- weights
  have hiter : ∀ (x : (MvPolynomial (Fin m) k)) (c n : ℕ), D^[c] x = 0 → c ≤ n → D^[n] x = 0 := by
    intro x c n hc hcn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hcn
    rw [add_comm, Function.iterate_add_apply, hc, Dzero]
  have hprev : ∀ (x : (MvPolynomial (Fin m) k)) (c : ℕ), x ≠ 0 → IsLeast {i | 0 < i ∧ D^[i] x = 0} c → D^[c - 1] x ≠ 0 := by
    intro x c hx hc h0
    rcases Nat.eq_zero_or_pos (c - 1) with h | h
    · rw [h] at h0; exact hx h0
    · have := hc.2 ⟨h, h0⟩; omega
  have hd0 : 0 < d := hd.1.1
  have he0 : 0 < e := he.1.1
  have σzero : ∀ n, (⇑σ)^[n] (0 : (MvPolynomial (Fin m) k)) = 0 := fun n => Function.iterate_fixed (map_zero σ) n
  have hzero : ∀ ij ∈ antidiagonal (d + e - 1), ((((d + e - 1).choose ij.1 : ℕ) : (MvPolynomial (Fin m) k)) *
      (D^[ij.1] f * (⇑σ)^[ij.1] (D^[ij.2] g))) = 0 := by
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases h : d ≤ ij.1
    · rw [hiter f d ij.1 hd.1.2 h]; simp
    · rw [hiter g e ij.2 he.1.2 (by omega), σzero]; simp
  have hN : D^[d + e - 2] (f * g) ≠ 0 := by
    rw [leib, Finset.sum_eq_single (d - 1, e - 1)]
    · have hC : (((d + e - 2).choose (d - 1) : ℕ) : (MvPolynomial (Fin m) k)) ≠ 0 := by
        rw [← map_natCast (MvPolynomial.C : k →+* (MvPolynomial (Fin m) k))]
        rw [Ne, MvPolynomial.C_eq_zero, CharP.cast_eq_zero_iff k p]
        intro hdvd
        have h1 := Nat.choose_mul_factorial_mul_factorial (show d - 1 ≤ d + e - 2 by omega)
        have h2 : p ∣ (d + e - 2).factorial := h1 ▸ (hdvd.mul_right _).mul_right _
        have := (Nat.Prime.dvd_factorial hp.out).mp h2
        omega
      refine mul_ne_zero hC (mul_ne_zero (hprev f d hf hd) ?_)
      intro h0
      exact hprev g e hg he (σ.injective.iterate (d - 1) (by rw [h0, σzero]))
    · intro ij hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases h : d ≤ ij.1
      · rw [hiter f d ij.1 hd.1.2 h]; simp
      · have : e ≤ ij.2 := by
          by_contra h'
          exact hne (Prod.ext (by simp; omega) (by simp; omega))
        rw [hiter g e ij.2 he.1.2 this, σzero]; simp
    · intro h; exfalso; apply h
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp; omega
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [leib]; exact Finset.sum_eq_zero hzero
  · rintro i ⟨hi0, hi⟩
    by_contra hlt
    exact hN (hiter (f * g) i (d + e - 2) hi (by omega))

end OMA.P1806_11024

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_11024.main := OMA.P1806_11024.main_proof
