import OMAStatements.S_mo_196734

-- Proof (Doğa Özden and Claude): weight a tree by ∏ wt(#children), wt 0 = X₀, wt 1 = X₁, wt 2 = 1.
-- Adding the largest label as a new leaf acts on the total weight as the derivation
-- D X₀ = X₀X₁, D X₁ = X₀, so the trees on m+1 vertices sum to Dᵐ X₀. D kills 2X₀ - X₁², hence by
-- the Leibniz rule 2 Dᵏ X₀ = ∑ C(k,j) Dʲ X₁ Dᵏ⁻ʲ X₁ (k ≥ 1); evaluating at (1,1) gives the zigzag recurrence.

open MvPolynomial Finset OMA.S_mo_196734

namespace MO196734

abbrev P := MvPolynomial (Fin 2) ℤ

noncomputable def D : Derivation ℤ P P :=
  MvPolynomial.mkDerivation ℤ (fun i : Fin 2 => if i = 0 then (X 0 * X 1 : P) else X 0)

lemma D_X0 : D (X 0) = X 0 * X 1 := by simp [D, mkDerivation_X]
lemma D_X1 : D (X 1) = X 0 := by simp [D, mkDerivation_X]

noncomputable def L : P →ₗ[ℤ] P := (D : P →ₗ[ℤ] P)

lemma L_apply (a : P) : L a = D a := rfl

lemma L_pow_succ (k : ℕ) (a : P) : (L ^ (k + 1)) a = L ((L ^ k) a) := by
  rw [pow_succ', Module.End.mul_apply]

lemma L_pow_succ' (k : ℕ) (a : P) : (L ^ (k + 1)) a = (L ^ k) (L a) := by
  rw [pow_succ, Module.End.mul_apply]

lemma leib (a b : P) (k : ℕ) :
    (L ^ k) (a * b) = ∑ ij ∈ antidiagonal k, k.choose ij.1 • ((L ^ ij.1) a * (L ^ ij.2) b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [L_pow_succ, ih, map_sum, Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j => (L ^ i) a * (L ^ j) b), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ij hij => ?_)
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rw [map_nsmul, L_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      L_pow_succ, L_pow_succ, L_apply, L_apply, ← Nat.choose_symm_of_eq_add hij.symm]
    simp only [nsmul_eq_mul]
    ring

noncomputable def ev : P →+* ℤ := MvPolynomial.eval (fun _ => (1 : ℤ))

noncomputable def U (k : ℕ) : ℤ := ev ((L ^ k) (X 0))
noncomputable def V (k : ℕ) : ℤ := ev ((L ^ k) (X 1))

lemma V_succ (k : ℕ) : V (k + 1) = U k := by
  simp only [V, U, L_pow_succ', L_apply, D_X1]

lemma V_zero : V 0 = 1 := by simp [V, ev]

lemma U_zero : U 0 = 1 := by simp [U, ev]

lemma two_U (k : ℕ) (hk : 1 ≤ k) :
    2 * U k = ∑ ij ∈ antidiagonal k, (k.choose ij.1 : ℤ) * (V ij.1 * V ij.2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h0 : D (X 0 + X 0 - X 1 * X 1) = 0 := by
    simp only [map_add, map_sub, Derivation.leibniz, D_X0, D_X1, smul_eq_mul]
    ring
  have h1 : (L ^ (j + 1)) (X 0 + X 0 - X 1 * X 1) = 0 := by
    rw [L_pow_succ', L_apply, h0, map_zero]
  rw [map_sub, map_add, sub_eq_zero, leib] at h1
  have h2 := congrArg ev h1
  rw [map_add, map_sum] at h2
  simp only [map_mul, nsmul_eq_mul, map_natCast] at h2
  simp only [U, V, two_mul, h2]

/-! ### The combinatorial side -/

noncomputable def wt : ℕ → P
  | 0 => X 0
  | 1 => X 1
  | _ + 2 => 1

lemma ev_wt (k : ℕ) : ev (wt k) = 1 := by
  rcases k with _ | _ | k <;> simp [wt, ev]

lemma D_wt (k : ℕ) : D (wt k) = if k ≤ 1 then X 0 * wt (k + 1) else 0 := by
  rcases k with _ | _ | k
  · simp [wt, D_X0]
  · simp [wt, D_X1]
  · simp [wt]

lemma D_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → P) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih, sum_insert ha, erase_insert ha,
      smul_eq_mul, smul_eq_mul, mul_sum, add_comm]
    congr 1
    refine sum_congr rfl (fun i hi => ?_)
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
      prod_insert (fun h => ha (mem_of_mem_erase h))]
    ring

def Tr (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter (fun p : Fin n → Fin n =>
    (∀ i : Fin n, (i : ℕ) = 0 → p i = i) ∧ (∀ i : Fin n, 0 < (i : ℕ) → p i < i) ∧
      ∀ v : Fin n, numChildren p v ≤ 2)

lemma count_eq (n : ℕ) : count n = (Tr n).card := rfl

noncomputable def W {n : ℕ} (p : Fin n → Fin n) : P := ∏ v, wt (numChildren p v)

noncomputable def S (n : ℕ) : P := ∑ p ∈ Tr n, W p

lemma ev_S (n : ℕ) : ev (S n) = (count n : ℤ) := by
  simp [S, W, map_sum, map_prod, ev_wt, count_eq]

def ext {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (x : Fin (m + 1)) : Fin (m + 2) → Fin (m + 2) :=
  fun i => if h : (i : ℕ) < m + 1 then (q ⟨i, h⟩).castSucc else x.castSucc

def res {m : ℕ} (p : Fin (m + 2) → Fin (m + 2)) : Fin (m + 1) → Fin (m + 1) :=
  fun v => ⟨(p v.castSucc : ℕ) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def lp {m : ℕ} (p : Fin (m + 2) → Fin (m + 2)) : Fin (m + 1) :=
  ⟨(p (Fin.last (m + 1)) : ℕ) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

lemma ext_val {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (x : Fin (m + 1)) (i : Fin (m + 2)) :
    ((ext q x i : Fin (m + 2)) : ℕ) = if h : (i : ℕ) < m + 1 then (q ⟨i, h⟩ : ℕ) else x := by
  unfold ext; split_ifs <;> rfl

lemma nc_ext {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (x : Fin (m + 1)) (w : Fin (m + 2)) :
    numChildren (ext q x) w =
      (∑ i : Fin (m + 1), if 0 < (i : ℕ) ∧ (q i).castSucc = w then 1 else 0) +
        (if x.castSucc = w then 1 else 0) := by
  unfold numChildren
  rw [card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl (fun i _ => ?_)
    have : ext q x i.castSucc = (q i).castSucc := by
      unfold ext; rw [dif_pos (by have := i.is_lt; simp; omega)]; rfl
    simp [this]
  · have : ext q x (Fin.last (m + 1)) = x.castSucc := by
      unfold ext; rw [dif_neg (by simp)]
    simp [this]

lemma nc_cs {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (x v : Fin (m + 1)) :
    numChildren (ext q x) v.castSucc = numChildren q v + if x = v then 1 else 0 := by
  rw [nc_ext]
  unfold numChildren
  rw [card_filter]
  simp [Fin.castSucc_inj]

lemma nc_last {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (x : Fin (m + 1)) :
    numChildren (ext q x) (Fin.last (m + 1)) = 0 := by
  rw [nc_ext]
  simp [Fin.castSucc_ne_last]

lemma W_ext {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (x : Fin (m + 1)) :
    W (ext q x) = (∏ v ∈ univ.erase x, wt (numChildren q v)) *
      (X 0 * wt (numChildren q x + 1)) := by
  unfold W
  rw [Fin.prod_univ_castSucc]
  simp only [nc_cs, nc_last]
  rw [← mul_prod_erase univ _ (mem_univ x)]
  simp only [if_true]
  have : ∏ v ∈ univ.erase x, wt (numChildren q v + if x = v then 1 else 0) =
      ∏ v ∈ univ.erase x, wt (numChildren q v) := by
    refine prod_congr rfl (fun v hv => ?_)
    rw [if_neg (Ne.symm (ne_of_mem_erase hv))]
    rfl
  rw [this]
  simp only [wt]
  ring

lemma L_W {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (_hq : ∀ v, numChildren q v ≤ 2) :
    L (W q) = ∑ x ∈ univ.filter (fun x => numChildren q x ≤ 1), W (ext q x) := by
  rw [L_apply, W, D_prod, sum_filter]
  refine sum_congr rfl (fun x _ => ?_)
  rw [D_wt, W_ext]
  split_ifs <;> simp

lemma res_val {m : ℕ} (p : Fin (m + 2) → Fin (m + 2)) (hp0 : ∀ i : Fin (m + 2), (i : ℕ) = 0 → p i = i)
    (hp1 : ∀ i : Fin (m + 2), 0 < (i : ℕ) → p i < i) (v : Fin (m + 1)) :
    ((res p v : Fin (m + 1)) : ℕ) = p v.castSucc := by
  unfold res
  simp only
  apply Nat.mod_eq_of_lt
  rcases Nat.eq_zero_or_pos (v : ℕ) with h | h
  · rw [hp0 _ (by simpa using h)]; simp; omega
  · have := hp1 v.castSucc (by simpa using h)
    rw [Fin.lt_def] at this
    simp at this
    omega

lemma lp_val {m : ℕ} (p : Fin (m + 2) → Fin (m + 2))
    (hp1 : ∀ i : Fin (m + 2), 0 < (i : ℕ) → p i < i) :
    ((lp p : Fin (m + 1)) : ℕ) = p (Fin.last (m + 1)) := by
  unfold lp
  simp only
  apply Nat.mod_eq_of_lt
  have := hp1 (Fin.last (m + 1)) (by simp)
  rw [Fin.lt_def] at this
  simpa using this

lemma ext_res {m : ℕ} (p : Fin (m + 2) → Fin (m + 2)) (hp0 : ∀ i : Fin (m + 2), (i : ℕ) = 0 → p i = i)
    (hp1 : ∀ i : Fin (m + 2), 0 < (i : ℕ) → p i < i) : ext (res p) (lp p) = p := by
  funext i
  apply Fin.ext
  rw [ext_val]
  split_ifs with h
  · rw [res_val p hp0 hp1]
    congr 2
  · rw [lp_val p hp1]
    have : i = Fin.last (m + 1) := Fin.ext (by simp; omega)
    rw [this]

lemma res_ext {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (x : Fin (m + 1)) : res (ext q x) = q := by
  funext v
  apply Fin.ext
  unfold res
  simp only [ext_val, Fin.val_castSucc, Fin.is_lt, dif_pos]
  exact Nat.mod_eq_of_lt (q _).is_lt

lemma lp_ext {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (x : Fin (m + 1)) : lp (ext q x) = x := by
  apply Fin.ext
  unfold lp
  simp only [ext_val, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
  exact Nat.mod_eq_of_lt x.is_lt

lemma mem_Tr {n : ℕ} (p : Fin n → Fin n) : p ∈ Tr n ↔
    ((∀ i : Fin n, (i : ℕ) = 0 → p i = i) ∧ (∀ i : Fin n, 0 < (i : ℕ) → p i < i) ∧
      ∀ v : Fin n, numChildren p v ≤ 2) := by
  simp [Tr]

lemma S_succ (m : ℕ) : S (m + 2) = L (S (m + 1)) := by
  rw [S, S, map_sum]
  have step : ∀ q ∈ Tr (m + 1), L (W q) =
      ∑ x ∈ univ.filter (fun x => numChildren q x ≤ 1), W (ext q x) :=
    fun q hq => L_W q ((mem_Tr q).1 hq).2.2
  rw [sum_congr rfl step, sum_sigma']
  symm
  refine Finset.sum_nbij' (fun a => ext a.1 a.2) (fun p => ⟨res p, lp p⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q, x⟩ ha
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at ha
    obtain ⟨hq, hx⟩ := ha
    obtain ⟨hq0, hq1, hq2⟩ := (mem_Tr q).1 hq
    show ext q x ∈ Tr (m + 2)
    rw [mem_Tr]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun v => ?_⟩
    · apply Fin.ext
      rw [ext_val, dif_pos (by omega)]
      have := hq0 ⟨i, by omega⟩ (by simpa using hi)
      rw [this]
    · rw [Fin.lt_def, ext_val]
      split_ifs with h
      · have := hq1 ⟨i, h⟩ hi
        rw [Fin.lt_def] at this
        simpa using this
      · have := x.is_lt
        omega
    · induction v using Fin.lastCases with
      | last => rw [nc_last]; omega
      | cast v =>
        rw [nc_cs]
        split_ifs with h
        · subst h; omega
        · have := hq2 v; omega
  · intro p hp
    rw [mem_Tr] at hp
    obtain ⟨hp0, hp1, hp2⟩ := hp
    have key : ∀ v, numChildren p v.castSucc = numChildren (res p) v + if lp p = v then 1 else 0 := by
      intro v
      have := nc_cs (res p) (lp p) v
      rwa [ext_res p hp0 hp1] at this
    simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_Tr]
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun v => ?_⟩, ?_⟩
    · apply Fin.ext
      rw [res_val p hp0 hp1, hp0 _ (by simpa using hi)]
      simpa using hi
    · rw [Fin.lt_def, res_val p hp0 hp1]
      have := hp1 i.castSucc (by simpa using hi)
      rw [Fin.lt_def] at this
      simpa using this
    · have := key v
      have := hp2 v.castSucc
      omega
    · have := key (lp p)
      have := hp2 (lp p).castSucc
      simp at *
      omega
  · rintro ⟨q, x⟩ _
    simp [res_ext, lp_ext]
  · intro p hp
    rw [mem_Tr] at hp
    exact ext_res p hp.1 hp.2.1
  · intro a _
    rfl

lemma S_one : S 1 = X 0 := by
  have hT : Tr 1 = {fun _ => 0} := by decide
  rw [S, hT, sum_singleton, W]
  have : numChildren (fun _ : Fin 1 => (0 : Fin 1)) 0 = 0 := by decide
  simp [this, wt]

lemma S_eq (m : ℕ) : S (m + 1) = (L ^ m) (X 0) := by
  induction m with
  | zero => simp [S_one]
  | succ m ih => rw [S_succ, ih, L_pow_succ]

lemma count_eq_V (n : ℕ) : ((if n = 0 then 1 else count n : ℕ) : ℤ) = V n := by
  rcases n with _ | m
  · simp [V_zero]
  · simp only [Nat.succ_ne_zero, if_false]
    rw [← ev_S, S_eq, V_succ]
    rfl

end MO196734

open MO196734 in
theorem MO196734.main_proof : IsZigzag (fun n => if n = 0 then 1 else count n) := by
  set E : ℕ → ℕ := fun n => if n = 0 then 1 else count n with hE
  have hV : ∀ n, (E n : ℤ) = V n := count_eq_V
  refine ⟨by simp [E], ?_, fun n hn => ?_⟩
  · have := hV 1
    rw [V_succ, U_zero] at this
    exact_mod_cast this
  · have h := two_U n hn
    rw [← V_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have : ((2 * E (n + 1) : ℕ) : ℤ) =
        ((∑ k ∈ Finset.range (n + 1), n.choose k * E k * E (n - k) : ℕ) : ℤ) := by
      push_cast
      rw [hV, h]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hV, hV]
      ring
    exact_mod_cast this


theorem OMA.solution : type_of% @OMA.S_mo_196734.main := MO196734.main_proof
