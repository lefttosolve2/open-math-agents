import OMAStatements.S_mo_386182

namespace OMA.X_mo_386182

open CoxeterSystem OMA.S_mo_386182

abbrev M : CoxeterMatrix (Fin 2) := CoxeterMatrix.G₂

noncomputable abbrev cs : CoxeterSystem M M.Group := M.toCoxeterSystem

theorem M01 : M 0 1 = 6 := rfl
theorem M10 : M 1 0 = 6 := rfl

def wd : Fin 12 → List (Fin 2) :=
  ![[], [0], [1], [0, 1], [1, 0], [0, 1, 0], [1, 0, 1], [0, 1, 0, 1], [1, 0, 1, 0],
    [0, 1, 0, 1, 0], [1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1]]

def step : Fin 2 → Fin 12 → Fin 12 :=
  ![![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10], ![2, 4, 0, 6, 1, 8, 3, 10, 5, 11, 7, 9]]

noncomputable def e (k : Fin 12) : M.Group := cs.wordProd (wd k)

theorem braid : cs.wordProd [0, 1, 0, 1, 0, 1] = cs.wordProd [1, 0, 1, 0, 1, 0] := by
  have h := cs.wordProd_braidWord_eq 0 1
  simpa [braidWord, M01, M10, alternatingWord] using h

theorem braidL : M.simple 0 * M.simple 1 * M.simple 0 * M.simple 1 * M.simple 0 * M.simple 1 =
    M.simple 1 * M.simple 0 * M.simple 1 * M.simple 0 * M.simple 1 * M.simple 0 := by
  have h := braid
  simp only [wordProd_cons, wordProd_nil, mul_one] at h
  simpa [mul_assoc] using h

theorem hs (i : Fin 2) : M.simple i * M.simple i = 1 := by
  simpa using cs.simple_mul_simple_self i

theorem hc (i : Fin 2) (x : M.Group) : M.simple i * (M.simple i * x) = x := by
  rw [← mul_assoc, hs, one_mul]

theorem step_spec (i : Fin 2) (k : Fin 12) : cs.simple i * e k = e (step i k) := by
  fin_cases i <;> fin_cases k <;>
    simp [e, wd, step, wordProd_cons, wordProd_nil, hs, hc]
  · simp only [← mul_assoc]; exact braidL.symm
  · simp only [← mul_assoc]; rw [← braidL]; simp [mul_assoc, hs]

def nf : List (Fin 2) → Fin 12
  | [] => 0
  | i :: ω => step i (nf ω)

theorem wordProd_nf (ω : List (Fin 2)) : cs.wordProd ω = e (nf ω) := by
  induction ω with
  | nil => simp [e, wd, nf]
  | cons i ω ih => rw [wordProd_cons, ih, step_spec]; rfl

theorem e_surj (w : M.Group) : ∃ k, e k = w := by
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced w
  exact ⟨nf ω, (wordProd_nf ω).symm⟩

def fD : Fin 2 → DihedralGroup 6 := ![DihedralGroup.sr 0, DihedralGroup.sr 1]

theorem fD_liftable : M.IsLiftable fD := by
  intro i i'
  fin_cases i <;> fin_cases i' <;> decide

theorem lift_wordProd (ω : List (Fin 2)) :
    cs.lift ⟨fD, fD_liftable⟩ (cs.wordProd ω) = (ω.map fD).prod := by
  induction ω with
  | nil => simp
  | cons i ω ih => rw [wordProd_cons, map_mul, ih, lift_apply_simple]; rfl

theorem wdD_inj : ∀ a b : Fin 12, ((wd a).map fD).prod = ((wd b).map fD).prod → a = b := by
  decide

theorem e_inj : Function.Injective e := by
  intro a b h
  have h' := congrArg (cs.lift ⟨fD, fD_liftable⟩) h
  simp only [e, lift_wordProd] at h'
  exact wdD_inj a b h'

theorem len_step : ∀ (i : Fin 2) (k : Fin 12), (wd (step i k)).length ≤ (wd k).length + 1 := by
  decide

theorem len_nf (ω : List (Fin 2)) : (wd (nf ω)).length ≤ ω.length := by
  induction ω with
  | nil => simp [nf, wd]
  | cons i ω ih => simp only [nf, List.length_cons]; exact (len_step i _).trans (by omega)

theorem length_e (k : Fin 12) : cs.length (e k) = (wd k).length := by
  apply le_antisymm (cs.length_wordProd_le _)
  obtain ⟨ω, hω, he⟩ := cs.exists_isReduced (e k)
  have h1 : cs.length (e k) = ω.length := by rw [he]; exact hω
  have h2 : nf ω = k := e_inj (by rw [← wordProd_nf, ← he])
  change (wd k).length ≤ cs.length (e k)
  rw [h1, ← h2]; exact len_nf ω

def invk : Fin 12 → Fin 12 := ![0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]

theorem nf_rev : ∀ k : Fin 12, nf (wd k).reverse = invk k := by decide

theorem e_inv (k : Fin 12) : (e k)⁻¹ = e (invk k) := by
  rw [e, ← wordProd_reverse, wordProd_nf, nf_rev]

end OMA.X_mo_386182

namespace OMA.X_mo_386182

open CoxeterSystem OMA.S_mo_386182

abbrev K := RatFunc ℝ

noncomputable abbrev v : K := RatFunc.X

noncomputable def ρ : Fin 2 → Matrix (Fin 2) (Fin 2) K :=
  ![!![-1, 0; 1, v ^ 2], !![v ^ 2, 3 * v ^ 2; 0, -1]]

theorem ρ0 : ρ 0 = !![-1, 0; 1, v ^ 2] := rfl
theorem ρ1 : ρ 1 = !![v ^ 2, 3 * v ^ 2; 0, -1] := rfl

theorem braidρ : ρ 0 * (ρ 1 * (ρ 0 * (ρ 1 * (ρ 0 * ρ 1)))) =
    ρ 1 * (ρ 0 * (ρ 1 * (ρ 0 * (ρ 1 * ρ 0)))) := by
  rw [ρ0, ρ1]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem isHecke : IsHeckeRep M (v ^ 2) ρ := by
  refine ⟨fun i => ?_, fun i i' hii' _ => ?_⟩
  · fin_cases i
    · show (ρ 0 - _) * (ρ 0 + 1) = 0
      rw [ρ0]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · show (ρ 1 - _) * (ρ 1 + 1) = 0
      rw [ρ1]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases i'
    · exact absurd rfl hii'
    · simpa [M01, alternatingWord] using braidρ
    · simpa [M10, alternatingWord] using braidρ.symm
    · exact absurd rfl hii'

end OMA.X_mo_386182

namespace OMA.X_mo_386182

open CoxeterSystem OMA.S_mo_386182

noncomputable def X (k : Fin 12) : Matrix (Fin 2) (Fin 2) K := ((wd k).map ρ).prod

theorem up_prod : ∀ (i : Fin 2) (k : Fin 12), (wd (step i k)).length = (wd k).length + 1 →
    ρ i * X k = X (step i k) := by
  intro i k h
  fin_cases i <;> fin_cases k <;> simp [wd, step, X] at h ⊢
  exact braidρ.symm

theorem red_prod (ω : List (Fin 2)) (hω : cs.IsReduced ω) : (ω.map ρ).prod = X (nf ω) := by
  induction ω with
  | nil => simp [nf, X, wd]
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have h1 : cs.length (cs.wordProd (i :: ω)) = ω.length + 1 := by
      rw [hω.eq]; simp
    have h2 : cs.length (cs.wordProd ω) = ω.length := hω'.eq
    rw [wordProd_nf, length_e] at h1 h2
    simp only [List.map_cons, List.prod_cons, ih hω', nf]
    apply up_prod
    simp only [nf] at h1
    omega

theorem hecke_e (k : Fin 12) : heckeT M ρ (e k) = X k := by
  have hs := Classical.choose_spec (M.toCoxeterSystem.exists_isReduced (e k))
  unfold heckeT redWord
  rw [red_prod _ hs.1]
  congr 1
  apply e_inj
  rw [← wordProd_nf]
  exact hs.2.symm

end OMA.X_mo_386182

namespace OMA.X_mo_386182

open CoxeterSystem OMA.S_mo_386182

theorem v_ne : v ≠ 0 := by
  intro h
  have := (transcendental_iff.mp (RatFunc.transcendental_X (K := ℝ))) Polynomial.X (by simpa using h)
  exact Polynomial.X_ne_zero this

theorem D_ne : v ^ 4 - v ^ 2 + 1 ≠ 0 := by
  intro h
  have := (transcendental_iff.mp (RatFunc.transcendental_X (K := ℝ)))
    (Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1) (by simpa using h)
  have h0 := congrArg (Polynomial.eval 0) this
  simp at h0

theorem schur_val : schurElement M (v ^ 2) ρ = 6 * (v ^ 4 - v ^ 2 + 1) / v ^ 2 := by
  have hbij : Function.Bijective e := ⟨e_inj, fun w => e_surj w⟩
  unfold schurElement
  rw [← finsum_comp e hbij, finsum_eq_sum_of_fintype]
  simp only [e_inv, hecke_e, length_e]
  simp [Fin.sum_univ_succ, X, wd, invk, ρ0, ρ1, Matrix.trace_fin_two]
  have hv := v_ne
  field_simp
  ring

end OMA.X_mo_386182

namespace OMA.X_mo_386182

open CoxeterSystem OMA.S_mo_386182

theorem irred : Algebra.adjoin K (Set.range ρ) = ⊤ := by
  set S := Algebra.adjoin K (Set.range ρ)
  have hA : ρ 0 ∈ S := Algebra.subset_adjoin ⟨0, rfl⟩
  have hB : ρ 1 ∈ S := Algebra.subset_adjoin ⟨1, rfl⟩
  have hP : ρ 0 + 1 ∈ S := S.add_mem hA S.one_mem
  have hQ : ρ 1 + 1 ∈ S := S.add_mem hB S.one_mem
  have hPQ : (ρ 0 + 1) * (ρ 1 + 1) ∈ S := S.mul_mem hP hQ
  have hQP : (ρ 1 + 1) * (ρ 0 + 1) ∈ S := S.mul_mem hQ hP
  have hv := v_ne
  have hD := D_ne
  set D := v ^ 4 - v ^ 2 + 1 with hDdef
  have e00 : Matrix.single 0 0 (1 : K) =
      ((v ^ 2 + 1) / D) • (ρ 1 + 1) + (-1 / D) • ((ρ 1 + 1) * (ρ 0 + 1)) := by
    rw [ρ0, ρ1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;> field_simp <;> ring
  have e01 : Matrix.single 0 1 (1 : K) =
      (-1 / D) • (ρ 1 + 1) + ((v ^ 2 + 1) / (3 * v ^ 2 * D)) • ((ρ 1 + 1) * (ρ 0 + 1)) := by
    rw [ρ0, ρ1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;> field_simp <;> ring
  have e10 : Matrix.single 1 0 (1 : K) =
      (-3 * v ^ 2 / D) • (ρ 0 + 1) + ((v ^ 2 + 1) / D) • ((ρ 0 + 1) * (ρ 1 + 1)) := by
    rw [ρ0, ρ1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;> field_simp <;> ring
  have e11 : Matrix.single 1 1 (1 : K) =
      ((v ^ 2 + 1) / D) • (ρ 0 + 1) + (-1 / D) • ((ρ 0 + 1) * (ρ 1 + 1)) := by
    rw [ρ0, ρ1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] <;> field_simp <;> ring
  have hE : ∀ i j : Fin 2, Matrix.single i j (1 : K) ∈ S := by
    intro i j
    fin_cases i <;> fin_cases j
    · show Matrix.single 0 0 (1 : K) ∈ S
      rw [e00]; exact S.add_mem (S.smul_mem hQ _) (S.smul_mem hQP _)
    · show Matrix.single 0 1 (1 : K) ∈ S
      rw [e01]; exact S.add_mem (S.smul_mem hQ _) (S.smul_mem hQP _)
    · show Matrix.single 1 0 (1 : K) ∈ S
      rw [e10]; exact S.add_mem (S.smul_mem hP _) (S.smul_mem hPQ _)
    · show Matrix.single 1 1 (1 : K) ∈ S
      rw [e11]; exact S.add_mem (S.smul_mem hP _) (S.smul_mem hPQ _)
  rw [eq_top_iff]
  intro x _
  rw [Matrix.matrix_eq_sum_single x]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  have : Matrix.single i j (x i j) = x i j • Matrix.single i j (1 : K) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact S.smul_mem (hE i j) _

end OMA.X_mo_386182

open OMA.X_mo_386182 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386182.main) := by
  intro h
  have hfin : Finite M.Group := Finite.of_surjective e (fun w => e_surj w)
  obtain ⟨N, p, hp, hS⟩ := h (Fin 2) M hfin K v (RatFunc.transcendental_X (K := ℝ)) 2 ρ
    (by norm_num) isHecke irred
  rw [schur_val] at hS
  have hv := v_ne
  have hS' : Polynomial.aeval v
      (Polynomial.C 6 * (Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1) * Polynomial.X ^ N -
        p * Polynomial.X ^ 2) = 0 := by
    have hvN : v ^ N ≠ 0 := pow_ne_zero _ hv
    field_simp at hS
    simp only [map_sub, map_mul, map_add, map_pow, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X]
    rw [show (algebraMap ℝ K) 6 = 6 from map_ofNat _ 6]
    linear_combination hS
  have hzero := (transcendental_iff.mp (RatFunc.transcendental_X (K := ℝ))) _ hS'
  have hc := congrArg (fun r => Polynomial.coeff r (N + 2)) hzero
  simp only [Polynomial.coeff_sub, Polynomial.coeff_zero] at hc
  rw [show N + 2 = 2 + N by omega, Polynomial.coeff_mul_X_pow, show 2 + N = N + 2 by omega,
    Polynomial.coeff_mul_X_pow] at hc
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
  have := hp N
  linarith
