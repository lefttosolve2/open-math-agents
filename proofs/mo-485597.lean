import OMAStatements.S_mo_485597
open Complex
namespace OMA.X_mo_485597
open OMA.S_mo_485597
def gg (k : Fin 4) : G := Multiplicative.ofAdd (show ZMod 4 from k)
noncomputable def s {R : Type} [Semiring R] (k : Fin 4) : MonoidAlgebra R G := MonoidAlgebra.single (gg k) 1

lemma ss {R : Type} [Semiring R] (j k : Fin 4) : (s j : MonoidAlgebra R G) * s k = s (j + k) := by
  simp only [s, MonoidAlgebra.single_mul_single, mul_one]; rfl

@[simp] lemma s_apply {R : Type} [Semiring R] (k j : Fin 4) : (s k : MonoidAlgebra R G).coeff (gg j) = if k = j then 1 else 0 := by
  simp only [s, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  congr 1

lemma gg_surj (x : G) : ∃ j, gg j = x := ⟨Multiplicative.toAdd x, rfl⟩

lemma single_eq {R : Type} [Semiring R] (j : Fin 4) (r : R) : MonoidAlgebra.single (gg j) r = r • (s j : MonoidAlgebra R G) := by
  simp [s, MonoidAlgebra.smul_single']

noncomputable def e : MonoidAlgebra ℂ G := (1/4 : ℂ) • (s 0 - I • s 1 - s 2 + I • s 3)

lemma ext4 {R : Type} [Semiring R] (x y : MonoidAlgebra R G) (h : ∀ j, x.coeff (gg j) = y.coeff (gg j)) : x = y := by
  ext m; obtain ⟨j, rfl⟩ := gg_surj m; exact h j

lemma sk_e (k : Fin 4) : s k * e = I ^ (k : ℕ) • e := by
  apply ext4; intro j
  simp only [e, mul_smul_comm, mul_add, mul_sub, ss, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, s_apply, smul_eq_mul, smul_sub, smul_add]
  fin_cases k <;> fin_cases j <;> simp <;> ring_nf <;> (try simp [I_sq]) <;> (try ring_nf) <;> (try simp [I_sq])

lemma mul_e (x : MonoidAlgebra ℂ G) : ∃ c : ℂ, x * e = c • e := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [add_mul, hc, hd, add_smul]⟩
  | single m r =>
    obtain ⟨j, rfl⟩ := gg_surj m
    exact ⟨r * I ^ (j : ℕ), by rw [single_eq, smul_mul_assoc, sk_e, smul_smul]⟩

lemma e_idem : e * e = e := by
  apply ext4; intro j
  simp only [e, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, add_mul, sub_mul, ss, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, s_apply, smul_eq_mul, smul_sub, smul_add]
  fin_cases j <;> simp <;> ring_nf <;> (try simp [I_sq]) <;> (try ring_nf)

lemma e_ne : e ≠ 0 := by
  intro h
  have := congrArg (fun x => x.coeff (gg 0)) h
  simp [e] at this

lemma prim_e : IsPrimitiveIdempotent e := by
  refine ⟨e_idem, e_ne, fun a b ha hb hab hba hsum => ?_⟩
  have h1 : a * e = a := by rw [← hsum, mul_add, ha.eq, hab, add_zero]
  obtain ⟨c, hc⟩ := mul_e a
  rw [hc] at h1
  have h2 : a * a = a := ha.eq
  rw [← h1, smul_mul_smul_comm, e_idem, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · have : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by rw [← h2]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases this with rfl | rfl
    · left; rw [← h1, zero_smul]
    · right; rw [one_smul] at h1; rw [h1] at hsum
      exact (add_eq_left).mp hsum
  · exact absurd h2 e_ne

lemma bar_e : e + bar e = (1/2 : ℂ) • (s 0 - s 2) := by
  apply ext4; intro j
  simp only [bar, e, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, s_apply, smul_eq_mul, smul_sub, smul_add]
  fin_cases j <;> simp [map_ofNat] <;> ring_nf

lemma not_idem : ¬ IsIdempotentElem ((1 / 2 : ℂ) • (e + bar e)) := by
  rw [bar_e, smul_smul]
  intro h
  have := congrArg (fun x => x.coeff (gg 0)) h.eq
  simp only [smul_mul_smul_comm, mul_sub, sub_mul, ss, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_sub, Finsupp.sub_apply, s_apply, smul_eq_mul] at this
  simp at this
  norm_num at this

noncomputable def E : MonoidAlgebra ℝ G := (1/2 : ℝ) • (s 0 - s 2)
noncomputable def F : MonoidAlgebra ℝ G := s 1 * E

lemma map_E : MonoidAlgebra.mapRingHom G Complex.ofRealHom E = e + bar e := by
  rw [bar_e]
  apply ext4; intro j
  simp only [E, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_sub, Finsupp.sub_apply, s_apply, smul_eq_mul]
  fin_cases j <;> simp

lemma sk_E (k : Fin 4) : s k * E = (![1, 0, -1, 0] k : ℝ) • E + (![0, 1, 0, -1] k : ℝ) • F := by
  apply ext4; intro j
  simp only [E, F, mul_smul_comm, mul_add, mul_sub, ss, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, s_apply, smul_eq_mul, smul_sub, smul_add]
  fin_cases k <;> fin_cases j <;> simp

lemma mul_E (x : MonoidAlgebra ℝ G) : ∃ u v : ℝ, x * E = u • E + v • F := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, c', hc⟩ := hx; obtain ⟨d, d', hd⟩ := hy
    exact ⟨c + d, c' + d', by rw [add_mul, hc, hd, add_smul, add_smul]; abel⟩
  | single m r =>
    obtain ⟨j, rfl⟩ := gg_surj m
    exact ⟨r * ![1, 0, -1, 0] j, r * ![0, 1, 0, -1] j, by
      rw [single_eq, smul_mul_assoc, sk_E, smul_add, smul_smul, smul_smul]⟩

lemma E_idem : E * E = E := by
  apply ext4; intro j
  simp only [E, smul_mul_smul_comm, mul_add, mul_sub, add_mul, sub_mul, ss, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.coeff_sub, Finsupp.sub_apply, s_apply, smul_eq_mul]
  fin_cases j <;> simp <;> ring_nf

lemma E_ne : E ≠ 0 := by
  intro h
  have := congrArg (fun x => x.coeff (gg 0)) h
  simp [E] at this

lemma prim_E : IsPrimitiveIdempotent E := by
  refine ⟨E_idem, E_ne, fun a b ha hb hab hba hsum => ?_⟩
  have h1 : a * E = a := by rw [← hsum, mul_add, ha.eq, hab, add_zero]
  obtain ⟨u, v, huv⟩ := mul_E a
  rw [huv] at h1
  have h2 : a * a = a := ha.eq
  rw [← h1] at h2
  have c0 := congrArg (fun x => x.coeff (gg 0)) h2
  have c1 := congrArg (fun x => x.coeff (gg 1)) h2
  simp only [E, F, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, add_mul, sub_mul, ss,
    MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, s_apply, smul_eq_mul, smul_sub, smul_add] at c0 c1
  simp at c0 c1
  ring_nf at c0 c1
  have hv : v = 0 := by
    by_contra hv
    have hu : u = 1 / 2 := by
      have : v * (2 * u - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hv
      · linarith
    subst hu
    nlinarith [sq_nonneg v]
  subst hv
  have hu : u = 0 ∨ u = 1 := by
    have : u * (u - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hu with rfl | rfl
  · left; rw [← h1]; simp
  · right; rw [← h1] at hsum; simp at hsum; exact hsum

end OMA.X_mo_485597

open OMA.X_mo_485597 in
theorem OMA.solution : type_of% @OMA.S_mo_485597.main :=
  ⟨e, prim_e, not_idem, E, prim_E, map_E⟩
