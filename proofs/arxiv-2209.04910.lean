import OMAStatements.S_arxiv_2209_04910

/-!
Source: Alexander A. Davydov, Stefano Marcugini and Fernanda Pambianco,
Orbits of the class O6 of lines external with respect to the twisted cubic
in PG(3,q), arXiv:2209.04910v1, Lemma 2.4.
Published in Mediterranean Journal of Mathematics 20, article160 (2023),
DOI 10.1007/s00009-023-02349-7 (refereed journal).
Uses: #140155 — canonical statement by @yhay81.

All proof code is newly written. The two affine substitutions connect
3*x^2+1=0 with nontrivial cube roots of unity. Cauchy's theorem and
Lagrange's theorem for the finite unit group give existence/nonexistence;
factorization of differences of squares gives the exact two-element root
set. This proves the entire finite-field root, not the orbit classification
conjecture in the paper's abstract. No quadratic reciprocity result is used.
-/

namespace OMA.FiniteField220904910

lemma cast_nonzero {F : Type*} [Field F] [Fintype F] (p : ℕ)
    (hp : p.Prime) (hq : Fintype.card F % p ≠ 0) : (p : F) ≠ 0 := by
  intro hzero
  letI : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hzero
  obtain ⟨r, _, hr⟩ := FiniteField.card F p
  have hd : p ∣ Fintype.card F := by
    rw [hr]
    exact dvd_pow_self p (n := (r : ℕ)) (Nat.ne_of_gt r.prop)
  exact hq (Nat.mod_eq_zero_of_dvd hd)

lemma no_root {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hq : Fintype.card F % 3 = 2) (x : F) : 3*x^2+1 ≠ 0 := by
  classical
  intro hx
  let z : F := (3*x-1)/2
  have hzpoly : z^2+z+1=0 := by
    dsimp [z]
    field_simp [h2]
    linear_combination (3 : F)*hx
  have hz1 : z ≠ 1 := by
    intro hz
    rw [hz] at hzpoly
    apply h3
    linear_combination hzpoly
  have hz3 : z^3=1 := by
    linear_combination (z-1)*hzpoly
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide)] at hz3
    exact zero_ne_one hz3
  let u : Fˣ := Units.mk0 z hz0
  have hu3 : u^3=1 := by
    apply Units.ext
    simpa [u] using hz3
  have hu1 : u ≠ 1 := by
    intro hu
    apply hz1
    simpa [u] using congrArg Units.val hu
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have huorder : orderOf u=3 := orderOf_eq_prime hu3 hu1
  have hd : 3 ∣ Fintype.card F-1 := by
    simpa only [huorder, Fintype.card_units] using (orderOf_dvd_card (x := u))
  have hm := Nat.mod_eq_zero_of_dvd hd
  omega

lemma exists_root {F : Type*} [Field F] [Fintype F]
    (h3 : (3 : F) ≠ 0) (hq : Fintype.card F % 3 = 1) :
    ∃ x : F, 3*x^2+1=0 := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    apply Nat.dvd_of_mod_eq_zero
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 hd
  let z : F := u
  have hz3 : z^3=1 := by
    have hp := pow_orderOf_eq_one u
    rw [hu] at hp
    simpa [z] using congrArg Units.val hp
  have hz1 : z ≠ 1 := by
    intro hz
    have hu1 : u=1 := by
      apply Units.ext
      exact hz
    have : orderOf u=1 := orderOf_eq_one_iff.mpr hu1
    omega
  have hzpoly : z^2+z+1=0 := by
    have hf : (z-1)*(z^2+z+1)=0 := by
      linear_combination hz3
    exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hz1)
  refine ⟨(2*z+1)/3, ?_⟩
  field_simp [h3]
  linear_combination (4 : F)*hzpoly

lemma count_roots {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (x : F) (hx : 3*x^2+1=0) :
    (Finset.univ.filter (fun y : F => 3*y^2+1=0)).card=2 := by
  have hx0 : x ≠ 0 := by
    intro hz
    simpa [hz] using hx
  have hneg : x ≠ -x := by
    intro hn
    have hz : (2 : F)*x=0 := by linear_combination hn
    exact (mul_ne_zero h2 hx0) hz
  have heq : Finset.univ.filter (fun y : F => 3*y^2+1=0)={x,-x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      have hf : (3 : F)*((y-x)*(y+x))=0 := by linear_combination hy-hx
      have hh : (y-x)*(y+x)=0 := (mul_eq_zero.mp hf).resolve_left h3
      rcases mul_eq_zero.mp hh with hh | hh
      · exact Or.inl (sub_eq_zero.mp hh)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hh)
    · rintro (rfl | rfl)
      · exact hx
      · simpa using hx
  rw [heq]
  simp [hneg]

theorem full_target : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F % 2 = 1 →
      (Fintype.card F % 3 = 2 → ∀ x : F, 3*x^2+1 ≠ 0) ∧
      (Fintype.card F % 3 = 1 →
        (Finset.univ.filter (fun x : F => 3*x^2+1=0)).card=2) := by
  intro F _ _ _ hodd
  have h2 : (2 : F) ≠ 0 := cast_nonzero 2 Nat.prime_two (by omega)
  constructor
  · intro hq
    have h3 : (3 : F) ≠ 0 := cast_nonzero 3 (by decide) (by omega)
    exact no_root h2 h3 hq
  · intro hq
    have h3 : (3 : F) ≠ 0 := cast_nonzero 3 (by decide) (by omega)
    obtain ⟨x,hx⟩ := exists_root h3 hq
    exact count_roots h2 h3 x hx

end OMA.FiniteField220904910


theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910.main :=
  OMA.FiniteField220904910.full_target
