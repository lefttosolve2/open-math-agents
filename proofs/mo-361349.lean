import OMAStatements.S_mo_361349
import Mathlib

namespace OMA.S_mo_361349

private def mkG (a b c d : ZMod 3) (h : a * d - b * c = 1) : G :=
  ⟨Matrix.of ![![a, b], ![c, d]], by simpa [Matrix.det_fin_two] using h⟩

private def rep : Fin 7 → G
  | 0 => mkG 0 1 2 0 (by decide)
  | 1 => mkG 0 1 2 1 (by decide)
  | 2 => mkG 0 1 2 2 (by decide)
  | 3 => mkG 0 2 1 1 (by decide)
  | 4 => mkG 0 2 1 2 (by decide)
  | 5 => mkG 1 0 0 1 (by decide)
  | 6 => mkG 2 0 0 2 (by decide)

private def clsOf (g : G) : Fin 7 :=
  let a := g.1 0 0
  let b := g.1 0 1
  let c := g.1 1 0
  let d := g.1 1 1
  if a + d = 0 then 0
  else if b = 0 ∧ c = 0 then if a = 1 then 5 else 6
  else if a + d = 1 then if b = 1 ∨ c = 2 then 1 else 3
  else if b = 1 ∨ c = 2 then 2 else 4

private lemma clsOf_eq_five_iff (g : G) : clsOf g = 5 ↔ g = 1 := by
  revert g
  decide

private lemma exists_conj_rep : ∀ g : G, ∃ h : G, h * rep (clsOf g) * h⁻¹ = g := by
  decide

private def countPairs (j i k : Fin 7) : ℕ :=
  (Finset.univ.filter (fun x : G => clsOf x = i ∧ clsOf (x⁻¹ * rep j) = k)).card

private lemma countPairs_symm : ∀ j i k : Fin 7, countPairs j i k = countPairs j k i := by
  decide

private lemma countPairs_diag_mod :
    ∀ j i : Fin 7,
      countPairs j i i % 2 =
        if (j = 1 ∧ (i = 2 ∨ i = 3)) ∨ (j = 4 ∧ (i = 2 ∨ i = 3)) ∨
           (j = 2 ∧ (i = 1 ∨ i = 4)) ∨ (j = 3 ∧ (i = 1 ∨ i = 4)) ∨
           (j = 5 ∧ (i = 5 ∨ i = 6)) then 1 else 0 := by
  decide

private lemma mul_coeff_eq_sum {K : Type*} [Field K] (f₁ f₂ : Algebra2 K) (y : G) :
    (f₁ * f₂).coeff y = ∑ x : G, f₁.coeff x * f₂.coeff (x⁻¹ * y) := by
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype]
  swap; · intro; simp
  apply Finset.sum_congr rfl
  intro x _
  rw [Finsupp.sum_fintype]
  swap; · intro; simp
  rw [Finset.sum_eq_single (x⁻¹ * y)]
  · simp
  · intro b _ hne
    have hne' : x * b ≠ y := fun h => hne (by rw [← h]; simp)
    simp [hne']
  · intro h0; exact absurd (Finset.mem_univ _) h0

private lemma central_conj {K : Type*} [Field K] {e : Algebra2 K} (he : Central e) (h g : G) :
    e.coeff (h * g * h⁻¹) = e.coeff g := by
  have h1 := congr_arg (fun f : Algebra2 K => f.coeff (h * g)) (he h)
  rw [mul_coeff_eq_sum, mul_coeff_eq_sum] at h1
  have hl : ∑ x : G, (MonoidAlgebra.single h (1 : K)).coeff x * e.coeff (x⁻¹ * (h * g)) =
      e.coeff g := by
    rw [Finset.sum_eq_single h]
    · simp
    · intro x _ hxh
      simp [MonoidAlgebra.coeff_single, hxh]
    · intro h0; exact absurd (Finset.mem_univ h) h0
  have hr : ∑ x : G, e.coeff x * (MonoidAlgebra.single h (1 : K)).coeff (x⁻¹ * (h * g)) =
      e.coeff (h * g * h⁻¹) := by
    rw [Finset.sum_eq_single (h * g * h⁻¹)]
    · have hinv : (h * g * h⁻¹)⁻¹ * (h * g) = h := by
        simp [mul_assoc]
      rw [hinv]
      simp
    · intro x _ hne
      have hne' : h ≠ x⁻¹ * (h * g) := fun hEq => hne (by
        have h2 : x * h = h * g := by
          simpa using congr_arg (x * ·) hEq
        calc x = x * h * h⁻¹ := (mul_inv_cancel_right x h).symm
          _ = h * g * h⁻¹ := by rw [h2])
      simp [MonoidAlgebra.coeff_single, hne']
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hl, hr] at h1
  exact h1.symm

private lemma char2_add_self {K : Type*} [Field K] [CharP K 2] (x : K) : x + x = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc x + x = (2 : K) * x := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma char2_nat_cast {K : Type*} [Field K] [CharP K 2] (n : ℕ) :
    (n : K) = ((n % 2 : ℕ) : K) := by
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [hdiv]
  push_cast
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [h2, zero_mul, zero_add]

private lemma coeff_sq_eq {K : Type*} [Field K] [CharP K 2] {e : Algebra2 K}
    (he : Central e) (j : Fin 7) :
    (e * e).coeff (rep j) =
      ∑ i : Fin 7, ((countPairs j i i % 2 : ℕ) : K) * (e.coeff (rep i) * e.coeff (rep i)) := by
  have he_cls : ∀ g : G, e.coeff g = e.coeff (rep (clsOf g)) := by
    intro g
    obtain ⟨h, hh⟩ := exists_conj_rep g
    conv_lhs => rw [← hh]
    exact central_conj he h (rep (clsOf g))
  let a : Fin 7 → K := fun i => e.coeff (rep i)
  have h1 : (e * e).coeff (rep j) =
      ∑ i : Fin 7, ∑ k : Fin 7, (countPairs j i k : K) * (a i * a k) := by
    rw [mul_coeff_eq_sum]
    calc ∑ x : G, e.coeff x * e.coeff (x⁻¹ * rep j)
        = ∑ x : G, a (clsOf x) * a (clsOf (x⁻¹ * rep j)) := by
          apply Finset.sum_congr rfl; intro x _
          rw [he_cls x, he_cls (x⁻¹ * rep j)]
      _ = ∑ p : Fin 7 × Fin 7, ∑ x ∈ Finset.univ.filter (fun x : G =>
            (clsOf x, clsOf (x⁻¹ * rep j)) = p), a p.1 * a p.2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : G => (clsOf x, clsOf (x⁻¹ * rep j)))
            (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro x hx
          have hp := (Finset.mem_filter.mp hx).2
          rw [← hp]
      _ = ∑ i : Fin 7, ∑ k : Fin 7, (countPairs j i k : K) * (a i * a k) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun x : G =>
              (clsOf x, clsOf (x⁻¹ * rep j)) = (i, k))).card = countPairs j i k := by
            rw [countPairs]
            congr 1
            ext x
            simp [Prod.ext_iff]
          rw [hcard]
  rw [h1]
  have hpair : ∑ i : Fin 7, ∑ k : Fin 7, (countPairs j i k : K) * (a i * a k) =
      ∑ i : Fin 7, (countPairs j i i : K) * (a i * a i) := by
    have hsplit : ∀ i : Fin 7, ∑ k : Fin 7, (countPairs j i k : K) * (a i * a k) =
        (countPairs j i i : K) * (a i * a i) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin 7 => i < k),
          (countPairs j i k : K) * (a i * a k) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin 7 => k < i),
          (countPairs j i k : K) * (a i * a k) := by
      intro i
      have hpart : (Finset.univ : Finset (Fin 7)) =
          insert i (Finset.univ.filter (fun k => i < k) ∪ Finset.univ.filter (fun k => k < i)) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy i k with h | rfl | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      have hdisj1 : i ∉ Finset.univ.filter (fun k => i < k) ∪ Finset.univ.filter (fun k => k < i) := by
        simp
      have hdisj2 : Disjoint (Finset.univ.filter (fun k => i < k))
          (Finset.univ.filter (fun k => k < i)) := by
        rw [Finset.disjoint_filter]; intro k _ h1 h2; exact lt_asymm h1 h2
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert hdisj1, Finset.sum_union hdisj2, add_assoc]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hoff : (∑ i : Fin 7, ∑ k ∈ Finset.univ.filter (fun k => i < k),
          (countPairs j i k : K) * (a i * a k)) +
        (∑ i : Fin 7, ∑ k ∈ Finset.univ.filter (fun k => k < i),
          (countPairs j i k : K) * (a i * a k)) = 0 := by
      have hswap : ∑ i : Fin 7, ∑ k ∈ Finset.univ.filter (fun k => k < i),
            (countPairs j i k : K) * (a i * a k) =
          ∑ i : Fin 7, ∑ k ∈ Finset.univ.filter (fun k => i < k),
            (countPairs j i k : K) * (a i * a k) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
          exact hp
        · intro p1 _ p2 _ h
          cases p1; cases p2; simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, h2⟩; cases eq_of_heq h2; rfl
        · intro q hq
          refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢
          exact hq
        · intro p _
          dsimp
          rw [countPairs_symm j p.1 p.2, mul_comm (a p.1) (a p.2)]
      rw [hswap, char2_add_self]
    rw [add_assoc, hoff, add_zero]
  rw [hpair]
  apply Finset.sum_congr rfl
  intro i _
  rw [char2_nat_cast]

private theorem w_main : type_of% @OMA.S_mo_361349.main := by
  intro K _ _ e he hidem
  let a : Fin 7 → K := fun i => e.coeff (rep i)
  have heq : ∀ j : Fin 7,
      a j = ∑ i : Fin 7, ((countPairs j i i % 2 : ℕ) : K) * (a i * a i) := by
    intro j
    have := congr_arg (fun f : Algebra2 K => f.coeff (rep j)) hidem
    rw [coeff_sq_eq he j] at this
    exact this.symm
  have h0 : a 0 = 0 := by
    have := heq 0; simp [countPairs_diag_mod] at this; exact this
  have h6 : a 6 = 0 := by
    have := heq 6; simp [countPairs_diag_mod] at this; exact this
  have h1 : a 1 = a 2 * a 2 + a 3 * a 3 := by
    have := heq 1; simp [Fin.sum_univ_seven, countPairs_diag_mod] at this; exact this
  have h4 : a 4 = a 2 * a 2 + a 3 * a 3 := by
    have := heq 4; simp [Fin.sum_univ_seven, countPairs_diag_mod] at this; exact this
  have h2 : a 2 = a 1 * a 1 + a 4 * a 4 := by
    have := heq 2; simp [Fin.sum_univ_seven, countPairs_diag_mod] at this; exact this
  have h3 : a 3 = a 1 * a 1 + a 4 * a 4 := by
    have := heq 3; simp [Fin.sum_univ_seven, countPairs_diag_mod] at this; exact this
  have h5 : a 5 = a 5 * a 5 + a 6 * a 6 := by
    have := heq 5; simp [Fin.sum_univ_seven, countPairs_diag_mod] at this; exact this
  have h14 : a 1 = a 4 := h1.trans h4.symm
  have ha2 : a 2 = 0 := by rw [h2, ← h14, char2_add_self]
  have ha3 : a 3 = 0 := by rw [h3, ← h14, char2_add_self]
  have ha1 : a 1 = 0 := by rw [h1, ha2, ha3, mul_zero, add_zero]
  have ha4 : a 4 = 0 := by rw [← h14, ha1]
  have ha5sq : a 5 * a 5 = a 5 := by
    rw [h6, mul_zero, add_zero] at h5
    exact h5.symm
  have ha5 : a 5 = 0 ∨ a 5 = 1 := by
    have hmul : a 5 * (a 5 - 1) = 0 := by
      rw [mul_sub, mul_one, ha5sq, sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have he_cls : ∀ g : G, e.coeff g = a (clsOf g) := by
    intro g
    obtain ⟨h, hh⟩ := exists_conj_rep g
    conv_lhs => rw [← hh]
    exact central_conj he h (rep (clsOf g))
  rcases ha5 with h50 | h51
  · left
    ext g
    rw [he_cls g]
    have : ∀ i : Fin 7, a i = 0 := by
      intro i; fin_cases i <;> assumption
    simp [this]
  · right
    ext g
    rw [he_cls g]
    by_cases hg : g = 1
    · subst hg
      have hc5 : clsOf (1 : G) = 5 := (clsOf_eq_five_iff 1).mpr rfl
      rw [hc5, h51]
      simp [MonoidAlgebra.one_def]
    · have hcne : clsOf g ≠ 5 := fun h => hg ((clsOf_eq_five_iff g).mp h)
      have ha0 : a (clsOf g) = 0 := by
        generalize clsOf g = i at hcne
        fin_cases i
        · exact h0
        · exact ha1
        · exact ha2
        · exact ha3
        · exact ha4
        · exact absurd rfl hcne
        · exact h6
      rw [ha0]
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Ne.symm hg]

end OMA.S_mo_361349

theorem OMA.solution : type_of% @OMA.S_mo_361349.main := OMA.S_mo_361349.w_main
