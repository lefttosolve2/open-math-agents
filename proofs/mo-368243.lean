import OMAStatements.S_mo_368243
import Mathlib

namespace OMA.P_mo_368243

open OMA.S_mo_368243 Polynomial

private theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hodd : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases hodd with ⟨k, hk⟩
  omega

private theorem eval_ne_zero_of_irreducible {p : ℕ} [Fact p.Prime] (a : ZMod p)
    (hirr : Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1)) (r : ZMod p) :
    ((X : (ZMod p)[X]) ^ 2 + C a * X + 1).eval r ≠ 0 := by
  intro hr
  rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨q, hq⟩
  have hdeg : ((X : (ZMod p)[X]) ^ 2 + C a * X + 1).natDegree = 2 := by
    have hlt : (C a * X + 1 : (ZMod p)[X]).natDegree < ((X : (ZMod p)[X]) ^ 2).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      have h1 : (C a * X : (ZMod p)[X]).natDegree ≤ 1 := by
        calc (C a * X : (ZMod p)[X]).natDegree
            ≤ (C a).natDegree + (X : (ZMod p)[X]).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by simp
          _ = 1 := by norm_num
      have h2 : (1 : (ZMod p)[X]).natDegree ≤ 1 := by simp
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le_of_degree_le (by exact_mod_cast h1) (by exact_mod_cast h2)) (by norm_num)
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at h0
    omega
  · have hq0 : q ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hq
      have := congrArg Polynomial.natDegree hq
      rw [hdeg, Polynomial.natDegree_zero] at this
      omega
    have hdeg2 := congrArg Polynomial.natDegree hq
    rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu] at hdeg2
    omega

private theorem card_squares_gt {p : ℕ} [Fact p.Prime] :
    p < 2 * (Finset.univ.image (fun x : ZMod p => x ^ 2)).card := by
  set Q : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  have h0Q : (0 : ZMod p) ∈ Q := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hmaps : ∀ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x ^ 2 ∈ Q.erase 0 := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨pow_ne_zero 2 hx.1, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hfiber : ∀ y ∈ Q.erase 0,
      (((Finset.univ : Finset (ZMod p)).erase 0).filter (fun x => x ^ 2 = y)).card ≤ 2 := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hy) with ⟨x0, _, rfl⟩
    have hsub : ((Finset.univ : Finset (ZMod p)).erase 0).filter (fun x => x ^ 2 = x0 ^ 2) ⊆
        ({x0, -x0} : Finset (ZMod p)) := by
      intro x hx
      have hsq : x ^ 2 = x0 ^ 2 := (Finset.mem_filter.mp hx).2
      have hfac : (x - x0) * (x + x0) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hcard : ((Finset.univ : Finset (ZMod p)).erase 0).card ≤ ∑ _y ∈ Q.erase 0, 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_le_sum hfiber
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0Q] at hcard
  have hQpos : 1 ≤ Q.card := Finset.one_le_card.mpr ⟨0, h0Q⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  omega

private theorem exists_diag_quad {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) (c : ZMod p) :
    ∃ s r : ZMod p, d * s ^ 2 + r ^ 2 = c := by
  set Q : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  set S : Finset (ZMod p) := Q.image (fun y => d * y)
  set T : Finset (ZMod p) := Q.image (fun y => c - y)
  have hScard : S.card = Q.card :=
    Finset.card_image_of_injective Q (mul_right_injective₀ hd)
  have hTcard : T.card = Q.card :=
    Finset.card_image_of_injective Q (fun _ _ h => by linear_combination -h)
  have hndisj : ¬ Disjoint S T := by
    intro hdisj
    have hu : (S ∪ T).card ≤ p := by
      have := Finset.card_le_univ (S ∪ T)
      rwa [ZMod.card] at this
    rw [Finset.card_union_of_disjoint hdisj, hScard, hTcard] at hu
    have hgt : p < 2 * Q.card := card_squares_gt (p := p)
    omega
  rw [Finset.not_disjoint_iff] at hndisj
  rcases hndisj with ⟨z, hzS, hzT⟩
  rcases Finset.mem_image.mp hzS with ⟨y1, hy1, rfl⟩
  rcases Finset.mem_image.mp hy1 with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hzT with ⟨y2, hy2, hz2⟩
  rcases Finset.mem_image.mp hy2 with ⟨r, _, rfl⟩
  exact ⟨s, r, by linear_combination -hz2⟩

private theorem psi_surjective {p : ℕ} [Fact p.Prime] (hodd : Odd p) (a : ZMod p)
    (hirr : Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1)) (t : ZMod p) :
    ∃ v : ZMod p × ZMod p, psi a v = t := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hodd
  have h1 := eval_ne_zero_of_irreducible a hirr 1
  have hm1 := eval_ne_zero_of_irreducible a hirr (-1)
  have hp2 : a + 2 ≠ 0 := by
    intro h
    apply h1
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one]
    linear_combination h
  have hm2 : 2 - a ≠ 0 := by
    intro h
    apply hm1
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one]
    linear_combination h
  set d : ZMod p := 4 - a ^ 2
  have hd : d ≠ 0 := by
    have hfac : d = (2 - a) * (a + 2) := by ring
    rw [hfac]
    exact mul_ne_zero hm2 hp2
  obtain ⟨s, r, hsr⟩ := exists_diag_quad hd (4 * d * t + (2 - a) ^ 2 + d)
  let y : ZMod p := (r - (2 - a)) * d⁻¹
  let x : ZMod p := (s + a * y + 1) * (2 : ZMod p)⁻¹
  refine ⟨(x, y), ?_⟩
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h4d : (4 : ZMod p) * d ≠ 0 := mul_ne_zero h4 hd
  apply mul_left_cancel₀ h4d
  have h2x : 2 * x - a * y - 1 = s := by
    dsimp [x]
    field_simp [h2]
    ring
  have hdy : d * y + (2 - a) = r := by
    dsimp [y]
    field_simp [hd]
    ring
  have hident : 4 * d * psi a (x, y) =
      d * (2 * x - a * y - 1) ^ 2 + (d * y + (2 - a)) ^ 2 - (2 - a) ^ 2 - d := by
    dsimp [psi, d]
    ring
  rw [hident, h2x, hdy]
  linear_combination hsr

theorem main_proof : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ a : ZMod p,
    Irreducible ((X : (ZMod p)[X]) ^ 2 + C a * X + 1) →
    ∃ R : Finset (ZMod p × ZMod p), R.card = p - 1 ∧
      Set.BijOn (psi a) (R : Set _) {t | t ≠ 0} := by
  intro p _ hodd a hirr
  let nz : Finset (ZMod p) := Finset.univ.erase 0
  let sec : ZMod p → ZMod p × ZMod p := fun t => Classical.choose (psi_surjective hodd a hirr t)
  have hsec : ∀ t : ZMod p, psi a (sec t) = t :=
    fun t => Classical.choose_spec (psi_surjective hodd a hirr t)
  have hinj : Function.Injective sec := fun t1 t2 h => by
    have := congrArg (psi a) h
    rwa [hsec, hsec] at this
  refine ⟨nz.image sec, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  · intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨t, ht, rfl⟩
    rw [hsec]
    exact (Finset.mem_erase.mp ht).1
  · intro v1 hv1 v2 hv2 heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv1) with ⟨t1, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv2) with ⟨t2, _, rfl⟩
    rw [hsec, hsec] at heq
    rw [heq]
  · intro t ht
    refine ⟨sec t, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, ?_, rfl⟩), hsec t⟩
    exact Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩

end OMA.P_mo_368243

theorem OMA.solution : type_of% @OMA.S_mo_368243.main := OMA.P_mo_368243.main_proof
