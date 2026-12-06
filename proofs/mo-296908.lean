import OMAStatements.S_mo_296908
import Mathlib
open OMA.S_mo_296908

lemma rho_val (g : G) (A : forms) : ((rho g A : forms) : M) = (g:M) * (A:M) * (g:M).transpose := rfl

lemma forms_symm (A : forms) : (A:M).transpose = A := A.2

lemma splitForm_val : (splitForm : M) = OMA.S_mo_296908.J := rfl

lemma det_J : OMA.S_mo_296908.J.det = -1 := by
  simp [OMA.S_mo_296908.J, Matrix.det_fin_two_of]

lemma part1 : Set.range (fun g : G => rho g splitForm) = {A : forms | (A : M).det ≠ 0} := by
  ext A
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨g, rfl⟩
    rw [rho_val, splitForm_val, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_J]
    have : IsUnit (g : M).det := (Matrix.isUnits_det_units g)
    have h := this.ne_zero
    simpa using h
  · intro hA
    have hs := forms_symm A
    set a := (A:M) 0 0 with ha
    set b := (A:M) 0 1 with hb
    set c := (A:M) 1 1 with hc
    have h10 : (A:M) 1 0 = b := by
      have := congrFun (congrFun hs 0) 1
      simpa [Matrix.transpose_apply] using this
    have hdet : a * c - b * b ≠ 0 := by
      have : (A:M).det = a * c - b * b := by
        rw [Matrix.det_fin_two, h10]
      rwa [this] at hA
    have hAeq : (A:M) = !![a, b; b, c] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, h10]
    obtain ⟨δ, hδ'⟩ : ∃ δ : ℂ, δ ^ 2 = b * b - a * c := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
    have hδ : δ * δ = b * b - a * c := by rw [← hδ']; ring
    have hδ0 : δ ≠ 0 := by
      intro h; apply hdet; rw [h] at hδ; linear_combination hδ
    obtain ⟨p, q, r, s, h1, h2, h3, h4⟩ : ∃ p q r s : ℂ, 2*p*q = a ∧ 2*r*s = c ∧ p*s+q*r = b ∧ p*s - q*r ≠ 0 := by
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := by
          intro h; apply hdet; simp [ha0, h]
        refine ⟨b, 0, c/2, 1, ?_, ?_, ?_, ?_⟩
        · simp [ha0]
        · ring
        · ring
        · simpa using hb0
      · refine ⟨1, a/2, (b-δ)/a, (b+δ)/2, ?_, ?_, ?_, ?_⟩
        · ring
        · field_simp
          linear_combination (-1 : ℂ) * hδ
        · field_simp; ring
        · have : (1:ℂ) * ((b+δ)/2) - a/2 * ((b-δ)/a) = δ := by field_simp; ring
          rw [this]; exact hδ0
    have hdg : (!![p, q; r, s] : M).det ≠ 0 := by
      rw [Matrix.det_fin_two_of]; exact h4
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (!![p, q; r, s]) hdg, ?_⟩
    apply Subtype.ext
    have hg : ((Matrix.GeneralLinearGroup.mkOfDetNeZero (!![p, q; r, s]) hdg : G) : M) = !![p, q; r, s] := rfl
    rw [rho_val, splitForm_val, hAeq, hg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_296908.J, Matrix.mul_apply, Fin.sum_univ_two] <;> first | linarith | linear_combination h1 | linear_combination h2 | linear_combination h3

lemma part2 : @IsOpen forms (TopologicalSpace.induced (fun A : forms => (A : M)) zariski)
      (Set.range (fun g : G => rho g splitForm)) := by
  rw [part1]
  refine (@isOpen_induced_iff forms M zariski _ _).2 ⟨principal (MvPolynomial.X (0,0) * MvPolynomial.X (1,1) - MvPolynomial.X (0,1) * MvPolynomial.X (1,0)), TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, rfl⟩, ?_⟩
  ext A
  simp [principal, Matrix.det_fin_two]

lemma part3 (A : forms) (i j : Fin 2) : ∃ p : MvPolynomial Coords ℂ, ∀ g : G,
      MvPolynomial.eval (fun ij => (g : M) ij.1 ij.2) p = (rho g A : M) i j := by
  refine ⟨∑ k : Fin 2, ∑ l : Fin 2, MvPolynomial.C ((A:M) k l) * MvPolynomial.X (i,k) * MvPolynomial.X (j,l), ?_⟩
  intro g
  rw [rho_val]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  ring

lemma part4 : stabilizerMatrices =
      (fun g : G => (g : M)) '' {g | rho g splitForm = splitForm} := by
  ext A
  constructor
  · intro hA
    have hA' : A * OMA.S_mo_296908.J * A.transpose = OMA.S_mo_296908.J := hA
    have hd : A.det ≠ 0 := by
      intro h
      have := congrArg Matrix.det hA'
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_J, h] at this
      norm_num at this
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hd, ?_, rfl⟩
    apply Subtype.ext
    show A * OMA.S_mo_296908.J * A.transpose = OMA.S_mo_296908.J
    exact hA'
  · rintro ⟨g, hg, rfl⟩
    have := congrArg Subtype.val hg
    exact this

lemma D_val (a : ℂˣ) : ((D a : G) : M) = Matrix.diagonal ![(a:ℂ), (a⁻¹ : ℂˣ)] := rfl

lemma part6 : Function.Injective D := by
  intro a b h
  have := congrArg (fun g : G => (g : M) 0 0) h
  simp [D_val] at this
  exact Units.ext this

lemma noNormZ : NoNormalUnipotents Z := by
  intro N hNZ _ hu
  rw [eq_bot_iff]
  intro n hn
  obtain ⟨a, rfl⟩ := hNZ hn
  have h1 := (hu (D a) hn).1
  simp [D_val] at h1
  have ha : (a : ℂ) ≠ 0 := a.ne_zero
  have h2 : ((a:ℂ) - 1) ^ 2 = 0 := by
    field_simp at h1
    linear_combination h1
  have h3 : (a : ℂ) = 1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    linear_combination this
  have : a = 1 := Units.ext h3
  rw [this, map_one]
  exact Subgroup.one_mem _

lemma conj_val (g gi : G) (hgi : g * gi = 1) (n : G) :
    ((g * n * g⁻¹ : G) : M) = (g:M) * (n:M) * (gi:M) := by
  rw [inv_eq_of_mul_eq_one_right hgi]; rfl

lemma key (N : Subgroup G) (hN : ∀ h ∈ (⊤ : Subgroup G), ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (hu : ∀ n ∈ N, Unipotent2 (n : M)) (g gi : G) (hgi : g * gi = 1) (n : G) (hn : n ∈ N) :
    ((n:M) * ((g:M) * (n:M) * (gi:M))) 0 0 + ((n:M) * ((g:M) * (n:M) * (gi:M))) 1 1 = 2 := by
  have h1 := hN g (Subgroup.mem_top _) n hn
  have h2 := N.mul_mem hn h1
  have := (hu _ h2).1
  rw [Matrix.GeneralLinearGroup.coe_mul, conj_val g gi hgi] at this
  exact this

lemma noNormTop : NoNormalUnipotents (⊤ : Subgroup G) := by
  intro N _ hN hu
  rw [eq_bot_iff]
  intro n hn
  have hu1 := hu n hn
  have htr := hu1.1
  have hdet := hu1.2
  rw [Matrix.det_fin_two] at hdet
  set p := (n:M) 0 0 with hp
  set q := (n:M) 0 1 with hq
  set r := (n:M) 1 0 with hr
  set s := (n:M) 1 1 with hs
  let g1 : G := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2:ℂ), 0; 0, 1] (by simp [Matrix.det_fin_two])
  let gi1 : G := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1/2:ℂ), 0; 0, 1] (by simp [Matrix.det_fin_two])
  have hg1 : g1 * gi1 = 1 := by
    apply Units.ext
    show (!![(2:ℂ), 0; 0, 1] * !![(1/2:ℂ), 0; 0, 1] : M) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let g2 : G := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0:ℂ), 1; 1, 0] (by simp [Matrix.det_fin_two])
  have hg2 : g2 * g2 = 1 := by
    apply Units.ext
    show (!![(0:ℂ), 1; 1, 0] * !![(0:ℂ), 1; 1, 0] : M) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e1 := key N hN hu g1 gi1 hg1 n hn
  have e2 := key N hN hu g2 g2 hg2 n hn
  have c1 : (g1 : M) = !![(2:ℂ), 0; 0, 1] := rfl
  have c1' : (gi1 : M) = !![(1/2:ℂ), 0; 0, 1] := rfl
  have c2 : (g2 : M) = !![(0:ℂ), 1; 1, 0] := rfl
  have hnM : (n:M) = !![p, q; r, s] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [c1, c1', hnM] at e1
  rw [c2, hnM] at e2
  simp only [Matrix.mul_fin_two] at e1 e2
  simp at e1 e2
  have hsub : s = 2 - p := by linear_combination htr
  have hps : p * s = 1 := by
    rw [hsub] at e1 hdet ⊢
    linear_combination 2 * e1 + 5 * hdet
  have hqr : q * r = 0 := by linear_combination hps - hdet
  have hqr2 : q ^ 2 + r ^ 2 = 0 := by linear_combination e2 - 2 * hps
  have hq0 : q = 0 := by
    have : (q + r) ^ 2 = 0 := by linear_combination hqr2 + 2 * hqr
    have h' : q + r = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have : q ^ 2 = 0 := by linear_combination q * h' - hqr
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have hr0 : r = 0 := by
    rcases mul_eq_zero.1 hqr with h | h
    · rw [h] at hqr2; simpa using hqr2
    · exact h
  have hp1 : p = 1 := by
    have : (p - 1) ^ 2 = 0 := by rw [hsub] at hps; linear_combination -hps
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linear_combination this
  have hs1 : s = 1 := by rw [hsub, hp1]; norm_num
  have : n = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← hp, ← hq, ← hr, ← hs, hp1, hq0, hr0, hs1] <;> first | rfl | assumption
  rw [this]; exact Subgroup.one_mem _

lemma diagU_val (a b : ℂˣ) : ((diagU a b : G) : M) = Matrix.diagonal ![(a:ℂ), (b:ℂ)] := rfl

lemma D_comm (a : ℂˣ) :
    ∃ g h : G, D a = g * h * g⁻¹ * h⁻¹ := by
  let h : G := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0:ℂ), 1; 1, 0] (by simp [Matrix.det_fin_two])
  have hh : h * h = 1 := by
    apply Units.ext
    show (!![(0:ℂ), 1; 1, 0] * !![(0:ℂ), 1; 1, 0] : M) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgg : diagU a 1 * diagU a⁻¹ 1 = 1 := by
    apply Units.ext
    show ((diagU a 1 : G) : M) * ((diagU a⁻¹ 1 : G) : M) = 1
    rw [diagU_val, diagU_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  refine ⟨diagU a 1, h, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hgg, inv_eq_of_mul_eq_one_right hh]
  apply Units.ext
  show ((D a : G) : M) = ((diagU a 1 : G) : M) * (h : M) * ((diagU a⁻¹ 1 : G) : M) * (h : M)
  have hm : (h : M) = !![(0:ℂ), 1; 1, 0] := rfl
  rw [D_val, diagU_val, diagU_val, hm]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

lemma part9 : Infinite (Abelianization.map Z.subtype).ker := by
  have hmem : ∀ x : Abelianization Z, x ∈ (Abelianization.map Z.subtype).ker := by
    intro x
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective x
    have hx : x = Abelianization.of z := hz.symm
    subst hx
    · rw [MonoidHom.mem_ker, Abelianization.map_of]
      obtain ⟨a, ha⟩ := z.2
      obtain ⟨g, h, hgh⟩ := D_comm a
      have : (Z.subtype z) = g * h * g⁻¹ * h⁻¹ := by
        rw [← hgh]; exact ha.symm
      rw [this]
      simp only [map_mul, map_inv]
      exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have hinf : Infinite (Abelianization Z) := by
    let e : Z ≃* ℂˣ := (MonoidHom.ofInjective part6).symm
    let f : Abelianization Z →* ℂˣ := Abelianization.lift e.toMonoidHom
    have hs : Function.Surjective f := by
      intro u
      refine ⟨Abelianization.of (e.symm u), ?_⟩
      simp [f]
    have : Infinite ℂˣ := Infinite.of_injective
      (fun n : ℕ => (Units.mk0 ((n:ℂ)+1) (by exact_mod_cast Nat.succ_ne_zero n)))
      (by intro m n h; have := congrArg Units.val h; simpa using this)
    exact Infinite.of_surjective f hs
  exact Infinite.of_injective (fun x : Abelianization Z => (⟨x, hmem x⟩ : (Abelianization.map Z.subtype).ker))
    (fun x y h => by simpa using h)

lemma D_entry00 (a : ℂˣ) : ((D a : G) : M) 0 0 = (a:ℂ) := by simp [D_val]
lemma D_entry11 (a : ℂˣ) : ((D a : G) : M) 1 1 = (a:ℂ)⁻¹ := by simp [D_val]
lemma D_entry01 (a : ℂˣ) : ((D a : G) : M) 0 1 = 0 := by simp [D_val]
lemma D_entry10 (a : ℂˣ) : ((D a : G) : M) 1 0 = 0 := by simp [D_val]

lemma laurent (p : MvPolynomial Coords ℂ) : ∃ (N : ℕ) (P : Polynomial ℂ), ∀ a : ℂˣ,
    MvPolynomial.eval (fun ij => ((D a : G) : M) ij.1 ij.2) p = P.eval (a:ℂ) / (a:ℂ)^N := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, Polynomial.C c, fun a => by simp⟩
  | add p q hp hq =>
    obtain ⟨N1, P1, h1⟩ := hp
    obtain ⟨N2, P2, h2⟩ := hq
    refine ⟨N1 + N2, P1 * Polynomial.X ^ N2 + P2 * Polynomial.X ^ N1, fun a => ?_⟩
    have ha : (a:ℂ) ≠ 0 := a.ne_zero
    rw [map_add, h1, h2]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    field_simp
    rw [pow_add]; ring
  | mul_X p n hp =>
    obtain ⟨N1, P1, h1⟩ := hp
    obtain ⟨i, j⟩ := n
    fin_cases i <;> fin_cases j
    · refine ⟨N1, P1 * Polynomial.X, fun a => ?_⟩
      have ha : (a:ℂ) ≠ 0 := a.ne_zero
      simp only [map_mul, MvPolynomial.eval_X, h1]
      simp [D_entry00]
      ring
    · exact ⟨0, 0, fun a => by simp [D_entry01]⟩
    · exact ⟨0, 0, fun a => by simp [D_entry10]⟩
    · refine ⟨N1 + 1, P1, fun a => ?_⟩
      have ha : (a:ℂ) ≠ 0 := a.ne_zero
      simp only [map_mul, MvPolynomial.eval_X, h1]
      simp [D_entry11]
      field_simp
      ring

lemma open_basis {u : Set M} (hu : @IsOpen M zariski u) {x : M} (hx : x ∈ u) :
    ∃ p : MvPolynomial Coords ℂ, x ∈ principal p ∧ principal p ⊆ u := by
  change TopologicalSpace.GenerateOpen _ u at hu
  induction hu generalizing x with
  | basic s hs =>
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, hx, subset_rfl⟩
  | univ => exact ⟨1, by simp [principal], fun _ _ => trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨p1, hp1, hs1⟩ := ihs hx.1
    obtain ⟨p2, hp2, hs2⟩ := iht hx.2
    refine ⟨p1 * p2, ?_, ?_⟩
    · simp only [principal, Set.mem_setOf_eq, map_mul] at *
      exact mul_ne_zero hp1 hp2
    · intro y hy
      simp only [principal, Set.mem_setOf_eq, map_mul] at hy hs1 hs2
      exact ⟨hs1 (left_ne_zero_of_mul hy), hs2 (right_ne_zero_of_mul hy)⟩
  | sUnion S _ ih =>
    obtain ⟨s, hsS, hxs⟩ := hx
    obtain ⟨p, hp, hps⟩ := ih s hsS hxs
    exact ⟨p, hp, fun y hy => ⟨s, hsS, hps hy⟩⟩

lemma torus_preconn : @IsPreconnected M zariski (Set.range fun a : ℂˣ => ((D a : G) : M)) := by
  intro u v hu hv hsub ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩
  obtain ⟨a0, rfl⟩ := hxS
  obtain ⟨b0, rfl⟩ := hyS
  obtain ⟨p, hp, hpu⟩ := open_basis hu hxu
  obtain ⟨p', hp', hpv⟩ := open_basis hv hyv
  obtain ⟨N1, P1, h1⟩ := laurent p
  obtain ⟨N2, P2, h2⟩ := laurent p'
  have hP1 : P1 ≠ 0 := by
    intro h
    have := h1 a0
    simp only [principal, Set.mem_setOf_eq] at hp
    apply hp
    rw [this, h]; simp
  have hP2 : P2 ≠ 0 := by
    intro h
    have := h2 b0
    simp only [principal, Set.mem_setOf_eq] at hp'
    apply hp'
    rw [this, h]; simp
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((P1 * P2).roots.toFinset ∪ {0})
  simp only [Finset.mem_union, Multiset.mem_toFinset, Finset.mem_singleton, not_or] at ht
  have ht0 : t ≠ 0 := ht.2
  have hroot : ¬ (P1 * P2).IsRoot t := fun h =>
    ht.1 ((Polynomial.mem_roots (mul_ne_zero hP1 hP2)).2 h)
  have hr : (P1 * P2).eval t ≠ 0 := hroot
  rw [Polynomial.eval_mul] at hr
  let a : ℂˣ := Units.mk0 t ht0
  refine ⟨((D a : G) : M), ⟨a, rfl⟩, hpu ?_, hpv ?_⟩
  · simp only [principal, Set.mem_setOf_eq]
    rw [h1 a]
    exact div_ne_zero (left_ne_zero_of_mul hr) (pow_ne_zero _ ht0)
  · simp only [principal, Set.mem_setOf_eq]
    rw [h2 a]
    exact div_ne_zero (right_ne_zero_of_mul hr) (pow_ne_zero _ ht0)

lemma principal_open (p : MvPolynomial Coords ℂ) : @IsOpen M zariski (principal p) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, rfl⟩

lemma stab_iff (A : M) : A ∈ stabilizerMatrices ↔
    A 0 0 * A 0 1 = 0 ∧ A 0 0 * A 1 1 + A 0 1 * A 1 0 = 1 ∧ A 1 0 * A 1 1 = 0 := by
  have hm : A * OMA.S_mo_296908.J * A.transpose =
      !![2 * (A 0 0 * A 0 1), A 0 0 * A 1 1 + A 0 1 * A 1 0;
         A 0 0 * A 1 1 + A 0 1 * A 1 0, 2 * (A 1 0 * A 1 1)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_296908.J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring
  show A * OMA.S_mo_296908.J * A.transpose = OMA.S_mo_296908.J ↔ _
  rw [hm]
  constructor
  · intro h
    have h00 : 2 * (A 0 0 * A 0 1) = 0 := by
      simpa [OMA.S_mo_296908.J] using congrFun (congrFun h 0) 0
    have h01 : A 0 0 * A 1 1 + A 0 1 * A 1 0 = 1 := by
      simpa [OMA.S_mo_296908.J] using congrFun (congrFun h 0) 1
    have h11 : 2 * (A 1 0 * A 1 1) = 0 := by
      simpa [OMA.S_mo_296908.J] using congrFun (congrFun h 1) 1
    exact ⟨by linear_combination h00 / 2, h01, by linear_combination h11 / 2⟩
  · rintro ⟨h1, h2, h3⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_296908.J, h1, h2, h3]

lemma part5 : @connectedComponentIn M zariski stabilizerMatrices (1 : M) =
      Set.range (fun a : ℂˣ => (D a : M)) := by
  letI : TopologicalSpace M := zariski
  have hS : Set.range (fun a : ℂˣ => ((D a : G) : M)) ⊆ stabilizerMatrices := by
    rintro _ ⟨a, rfl⟩
    rw [stab_iff]
    beta_reduce
    rw [D_entry00, D_entry11, D_entry01, D_entry10]
    refine ⟨by simp, ?_, by simp⟩
    simp [a.ne_zero]
  have h1S : (1 : M) ∈ Set.range (fun a : ℂˣ => ((D a : G) : M)) := ⟨1, by simp⟩
  apply Set.Subset.antisymm
  · set C := connectedComponentIn stabilizerMatrices (1 : M) with hC
    have hCs : C ⊆ stabilizerMatrices := connectedComponentIn_subset _ _
    have h1C : (1 : M) ∈ C := mem_connectedComponentIn (hS h1S)
    have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
    have huo : IsOpen {A : M | ¬ (A 0 0 = 0 ∧ A 1 1 = 0)} := by
      have : {A : M | ¬ (A 0 0 = 0 ∧ A 1 1 = 0)} =
          principal (MvPolynomial.X (0,0)) ∪ principal (MvPolynomial.X (1,1)) := by
        ext A; simp [principal]; tauto
      rw [this]; exact (principal_open _).union (principal_open _)
    have hvo : IsOpen {A : M | ¬ (A 0 1 = 0 ∧ A 1 0 = 0)} := by
      have : {A : M | ¬ (A 0 1 = 0 ∧ A 1 0 = 0)} =
          principal (MvPolynomial.X (0,1)) ∪ principal (MvPolynomial.X (1,0)) := by
        ext A; simp [principal]; tauto
      rw [this]; exact (principal_open _).union (principal_open _)
    have hcover : ∀ A ∈ stabilizerMatrices, (A 0 1 = 0 ∧ A 1 0 = 0) ∨ (A 0 0 = 0 ∧ A 1 1 = 0) := by
      intro A hA
      obtain ⟨e1, e2, e3⟩ := (stab_iff A).1 hA
      by_cases hp : A 0 0 = 0
      · right
        refine ⟨hp, ?_⟩
        have : A 0 1 * A 1 0 = 1 := by simpa [hp] using e2
        have hr : A 1 0 ≠ 0 := right_ne_zero_of_mul_eq_one this
        rcases mul_eq_zero.1 e3 with h | h
        · exact absurd h hr
        · exact h
      · left
        have hq : A 0 1 = 0 := by
          rcases mul_eq_zero.1 e1 with h | h
          · exact absurd h hp
          · exact h
        refine ⟨hq, ?_⟩
        have : A 0 0 * A 1 1 = 1 := by simpa [hq] using e2
        have hs : A 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one this
        rcases mul_eq_zero.1 e3 with h | h
        · exact h
        · exact absurd h hs
    have hdisj : ∀ A ∈ stabilizerMatrices, ¬ ((A 0 1 = 0 ∧ A 1 0 = 0) ∧ (A 0 0 = 0 ∧ A 1 1 = 0)) := by
      intro A hA ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      obtain ⟨e1, e2, e3⟩ := (stab_iff A).1 hA
      rw [h1, h2, h3, h4] at e2; simp at e2
    have key : ∀ x ∈ C, x 0 1 = 0 ∧ x 1 0 = 0 := by
      by_contra hne
      push_neg at hne
      obtain ⟨x, hxC, hx⟩ := hne
      have hxv : x ∈ {A : M | ¬ (A 0 1 = 0 ∧ A 1 0 = 0)} := by
        intro h; exact hx h.1 h.2
      obtain ⟨z, hz1, hz2, hz3⟩ := hpre _ _ huo hvo (by
        intro y hy
        rcases hcover y (hCs hy) with h | h
        · left; intro h'; exact hdisj y (hCs hy) ⟨h, h'⟩
        · right; intro h'; exact hdisj y (hCs hy) ⟨h', h⟩)
        ⟨1, h1C, by simp⟩ ⟨x, hxC, hxv⟩
      rcases hcover z (hCs hz1) with h | h
      · exact hz3 h
      · exact hz2 h
    intro x hx
    have hxs := hCs hx
    obtain ⟨k1, k2⟩ := key x hx
    obtain ⟨e1, e2, e3⟩ := (stab_iff x).1 hxs
    rw [k1, k2] at e2
    simp at e2
    have hp : x 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one e2
    refine ⟨Units.mk0 (x 0 0) hp, ?_⟩
    have hs : x 1 1 = (x 0 0)⁻¹ := by
      field_simp; linear_combination e2
    ext i j; fin_cases i <;> fin_cases j <;> simp [D_val, hs, k1, k2]
  · exact (torus_preconn.subset_connectedComponentIn h1S hS)

theorem OMA.solution : type_of% @OMA.S_mo_296908.main :=
  ⟨part1, part2, fun A i j => part3 A i j, part4, part5, part6, noNormTop, noNormZ, part9⟩
