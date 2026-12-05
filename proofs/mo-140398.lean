import OMAStatements.S_mo_140398

namespace OMA.P_mo_140398

open OMA.S_mo_140398
open scoped BigOperators

private lemma conjC_involutive (C : Set V) : conjC (conjC C) = C := by
  ext v
  simp only [conjC, Set.mem_ofPred_eq, star_star]

private def conjCoeff {d : ℕ} (a : Coeff d) : Coeff d :=
  fun i j => star (a i j)

private lemma val_conjCoeff {d : ℕ} (a : Coeff d) (t : ℂ) :
    val (conjCoeff a) t = fun j => star (val a (star t) j) := by
  funext j
  simp only [val, conjCoeff, star_sum, star_mul, star_pow, star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma topv_conjCoeff {d : ℕ} (a : Coeff d) :
    topv (conjCoeff a) = fun j => star (topv a j) := rfl

private lemma conjC_cone {d : ℕ} (a : Coeff d) :
    conjC (cone a) = cone (conjCoeff a) := by
  ext v
  simp only [conjC, cone, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨t, s, h⟩ | ⟨s, h⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      funext j
      have hj := congrFun h j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      have hj' := congrArg star hj
      simp only [star_star, star_mul] at hj'
      simp only [Pi.smul_apply, smul_eq_mul, val_conjCoeff, star_star]
      simpa [mul_comm] using hj'
    · right
      refine ⟨star s, ?_⟩
      funext j
      have hj := congrFun h j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      have hj' := congrArg star hj
      simp only [star_star, star_mul] at hj'
      simp only [Pi.smul_apply, smul_eq_mul, topv_conjCoeff]
      simpa [mul_comm] using hj'
  · rintro (⟨t, s, h⟩ | ⟨s, h⟩)
    · left
      refine ⟨star t, star s, ?_⟩
      funext j
      have hj := congrFun h j
      simp only [Pi.smul_apply, smul_eq_mul, val_conjCoeff] at hj
      have hj' := congrArg star hj
      simp only [star_mul, star_star] at hj'
      simp only [Pi.smul_apply, smul_eq_mul]
      simpa [mul_comm] using hj'
    · right
      refine ⟨star s, ?_⟩
      funext j
      have hj := congrFun h j
      simp only [Pi.smul_apply, smul_eq_mul, topv_conjCoeff] at hj
      have hj' := congrArg star hj
      simp only [star_mul, star_star] at hj'
      simp only [Pi.smul_apply, smul_eq_mul]
      simpa [mul_comm] using hj'

private lemma good_conjCoeff {d : ℕ} {a : Coeff d} (ha : good a) : good (conjCoeff a) := by
  rcases ha with ⟨htop, hval, E, hE⟩
  refine ⟨?_, ?_, E.image star, ?_⟩
  · intro h0
    apply htop
    funext j
    have hj := congrFun h0 j
    simp only [topv_conjCoeff, Pi.zero_apply] at hj
    exact star_eq_zero.mp hj
  · intro t h0
    apply hval (star t)
    funext j
    have hj := congrFun h0 j
    simp only [val_conjCoeff, Pi.zero_apply] at hj
    exact star_eq_zero.mp hj
  · intro t ht u s heq
    have ht' : star t ∉ E := by
      intro hmem
      exact ht (Finset.mem_image.mpr ⟨star t, hmem, star_star t⟩)
    have heq' : val a (star t) = (star s) • val a (star u) := by
      funext j
      have hj := congrFun heq j
      simp only [val_conjCoeff, Pi.smul_apply, smul_eq_mul] at hj
      have hj' := congrArg star hj
      simp only [star_mul, star_star] at hj'
      simp only [Pi.smul_apply, smul_eq_mul]
      simpa [mul_comm] using hj'
    have hst := hE (star t) ht' (star u) (star s) heq'
    simpa [star_star] using congrArg star hst

private lemma conjC_mem_curves {d : ℕ} {p : Fin (3 * d - 1) → Fin 3 → ℝ} {C : Set V}
    (hC : C ∈ curves d p) : conjC C ∈ curves d p := by
  rcases hC with ⟨⟨a, ha, rfl⟩, hp⟩
  refine ⟨⟨conjCoeff a, good_conjCoeff ha, conjC_cone a⟩, ?_⟩
  intro i
  simp only [conjC, Set.mem_ofPred_eq, Complex.star_def, Complex.conj_ofReal]
  exact hp i

private lemma card_fixed_mod_two {α : Type*} [DecidableEq α] (f : α → α)
    (hinv : ∀ x, f (f x) = x) :
    ∀ (n : ℕ) (S : Finset α), S.card ≤ n → (∀ x ∈ S, f x ∈ S) →
      (S.filter (fun x => f x = x)).card % 2 = S.card % 2 := by
  intro n
  induction n with
  | zero =>
    intro S hle _
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst h0
    simp
  | succ m ih =>
    intro S hle hpres
    by_cases hall : ∀ x ∈ S, f x = x
    · have hf : S.filter (fun x => f x = x) = S := Finset.filter_true_of_mem hall
      rw [hf]
    · push Not at hall
      obtain ⟨x, hxS, hfx⟩ := hall
      have hfxS : f x ∈ S := hpres x hxS
      let S' : Finset α := (S.erase x).erase (f x)
      have hS'_card : S'.card + 2 = S.card := by
        have hfx_mem : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx, hfxS⟩
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_mem
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hxS
        omega
      have hS'_pres : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        refine ⟨?_, ?_, hpres y hy.2.2⟩
        · intro h1
          have := congrArg f h1
          rw [hinv, hinv] at this
          exact hy.2.1 this
        · intro h1
          have := congrArg f h1
          rw [hinv] at this
          exact hy.1 this
      have hfilt : S'.filter (fun y => f y = y) = S.filter (fun y => f y = y) := by
        ext y
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hyS⟩, hfy⟩
          exact ⟨hyS, hfy⟩
        · rintro ⟨hyS, hfy⟩
          refine ⟨⟨?_, ?_, hyS⟩, hfy⟩
          · rintro rfl
            rw [hinv] at hfy
            exact hfx hfy.symm
          · rintro rfl
            exact hfx hfy
      have hih := ih S' (by omega) hS'_pres
      rw [hfilt] at hih
      rw [hih, ← hS'_card]
      omega

theorem solution : type_of% @OMA.S_mo_140398.main := by
  intro d N _ p _ S hS hcard
  classical
  have hpres : ∀ C ∈ S, conjC C ∈ S := by
    intro C hC
    have h1 : C ∈ curves d p := by
      rw [← hS]
      exact hC
    have h2 : conjC C ∈ curves d p := conjC_mem_curves h1
    rw [← hS] at h2
    exact h2
  have hmod := card_fixed_mod_two conjC conjC_involutive S.card S le_rfl hpres
  rw [hcard] at hmod
  convert hmod

end OMA.P_mo_140398

theorem OMA.solution : type_of% @OMA.S_mo_140398.main :=
  OMA.P_mo_140398.solution
