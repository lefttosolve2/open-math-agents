/- Append to the kernel-checked LonelyRunner18_All.lean.
   Quantitative modular shift theorem, combined with the waiting-time lemma.
   Candidate Lean formalization; no new axioms or sorry.
   The prime-19 example obstructs one finite grid, not the conjecture. -/

namespace LonelyRunner18ShiftAttack

open LonelyRunnerInterval LonelyRunner18Extensions

noncomputable def badShifts (q : ℕ) (v : ℤ) (t : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range q).filter (fun j =>
    ∃ z : ℤ, |(v:ℝ)*(t+(j:ℝ)/(q:ℝ))-(z:ℝ)| < 1/18)

theorem mem_badShifts (q : ℕ) (v : ℤ) (t : ℝ) (j : ℕ) :
    j ∈ badShifts q v t ↔ j < q ∧
      ∃ z : ℤ, |(v:ℝ)*(t+(j:ℝ)/(q:ℝ))-(z:ℝ)| < 1/18 := by
  classical
  simp [badShifts]

-- A unit speed forbids at most c shifts when q <= 9*c.
theorem bad_shift_count (q c : ℕ) (v : ℤ) (t : ℝ)
    (hq : 0 < q) (hqc : q ≤ 9*c)
    (hcop : IsCoprime v (q:ℤ)) : (badShifts q v t).card ≤ c := by
  classical
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hqcR : (q:ℝ) ≤ 9*(c:ℝ) := by exact_mod_cast hqc
  let P := fun j : ℕ => ∃ z : ℤ,
    |(v:ℝ)*(t+(j:ℝ)/(q:ℝ))-(z:ℝ)| < 1/18
  let Z : ℕ → ℤ := fun j => if h : P j then Classical.choose h else 0
  let K : ℕ → ℤ := fun j => v*(j:ℤ)-(q:ℤ)*Z j
  let L : ℝ := -(q:ℝ)*(v:ℝ)*t-(q:ℝ)/18
  let b : ℤ := ⌊L⌋+1
  let F : ℕ → ℕ := fun j => (K j-b).toNat
  have hband : ∀ j ∈ badShifts q v t,
      L < (K j:ℝ) ∧ (K j:ℝ) < L+(q:ℝ)/9 := by
    intro j hj
    have hjP : P j := ((mem_badShifts q v t j).mp hj).2
    have hz : |(v:ℝ)*(t+(j:ℝ)/(q:ℝ))-(Z j:ℝ)| < 1/18 := by
      simpa only [Z, dif_pos hjP] using Classical.choose_spec hjP
    have hlo := (abs_lt.mp hz).1
    have hhi := (abs_lt.mp hz).2
    have hlo' := mul_lt_mul_of_pos_left hlo hqR
    have hhi' := mul_lt_mul_of_pos_left hhi hqR
    have he : (q:ℝ)*((v:ℝ)*(t+(j:ℝ)/(q:ℝ))-(Z j:ℝ)) =
        (q:ℝ)*(v:ℝ)*t+(K j:ℝ) := by
      dsimp [K]
      push_cast
      field_simp [ne_of_gt hqR] <;> ring
    rw [he] at hlo' hhi'
    dsimp [L]
    constructor <;> linarith
  have hlow : ∀ j ∈ badShifts q v t, b ≤ K j := by
    intro j hj
    have h := (Int.floor_le L).trans_lt (hband j hj).1
    have hi : ⌊L⌋ < K j := by exact_mod_cast h
    dsimp [b]
    omega
  have hhigh : ∀ j ∈ badShifts q v t, K j < b+(c:ℤ) := by
    intro j hj
    have h := (hband j hj).2
    have hb := Int.lt_floor_add_one L
    have hr : (K j:ℝ) < ((b+(c:ℤ):ℤ):ℝ) := by
      dsimp [b]
      push_cast
      linarith
    exact_mod_cast hr
  have hF : ∀ j ∈ badShifts q v t, (F j:ℤ) = K j-b := by
    intro j hj
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (hlow j hj))
  have hcard : (badShifts q v t).card ≤ (Finset.range c).card := by
    apply Finset.card_le_card_of_injOn F
    · intro j hj
      change j ∈ badShifts q v t at hj
      change F j ∈ Finset.range c
      rw [Finset.mem_range]
      have hh : (F j:ℤ) < (c:ℤ) := by
        rw [hF j hj]
        linarith [hhigh j hj]
      exact_mod_cast hh
    · intro j hj k hk he
      change j ∈ badShifts q v t at hj
      change k ∈ badShifts q v t at hk
      have hjq := ((mem_badShifts q v t j).mp hj).1
      have hkq := ((mem_badShifts q v t k).mp hk).1
      have hK : K j = K k := by
        have h := congrArg (fun x : ℕ => (x:ℤ)) he
        rw [hF j hj, hF k hk] at h
        linarith
      have hm : v*((j:ℤ)-(k:ℤ)) = (q:ℤ)*(Z j-Z k) := by
        dsimp [K] at hK
        linarith
      obtain ⟨A,B,hAB⟩ := hcop
      have hD : (q:ℤ) ∣ (j:ℤ)-(k:ℤ) := by
        refine ⟨A*(Z j-Z k)+B*((j:ℤ)-(k:ℤ)), ?_⟩
        calc
          (j:ℤ)-(k:ℤ) = (A*v+B*(q:ℤ))*((j:ℤ)-(k:ℤ)) := by rw [hAB, one_mul]
          _ = A*(v*((j:ℤ)-(k:ℤ)))+B*(q:ℤ)*((j:ℤ)-(k:ℤ)) := by ring
          _ = (q:ℤ)*(A*(Z j-Z k)+B*((j:ℤ)-(k:ℤ))) := by rw [hm]; ring
      have hlt : ((j:ℤ)-(k:ℤ)).natAbs < (q:ℤ).natAbs := by
        simp only [Int.natAbs_natCast]
        omega
      have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hD hlt
      omega

  simpa using hcard

noncomputable def forbiddenUnion (q : ℕ) (t : ℝ) : List ℤ → Finset ℕ
  | [] => ∅
  | v::vs => badShifts q v t ∪ forbiddenUnion q t vs

theorem forbidden_count (q c : ℕ) (t : ℝ) (B : List ℤ)
    (hq : 0 < q) (hqc : q ≤ 9*c)
    (hcop : ∀ v ∈ B, IsCoprime v (q:ℤ)) :
    (forbiddenUnion q t B).card ≤ c*B.length := by
  induction B with
  | nil => simp [forbiddenUnion]
  | cons v vs ih =>
    have hv := bad_shift_count q c v t hq hqc (hcop v (by simp))
    have ht := ih (fun w hw => hcop w (by simp [hw]))
    calc
      (forbiddenUnion q t (v::vs)).card ≤
          (badShifts q v t).card+(forbiddenUnion q t vs).card :=
        Finset.card_union_le _ _
      _ ≤ c+c*vs.length := Nat.add_le_add hv ht
      _ = c*(v::vs).length := by simp [Nat.mul_succ, Nat.add_comm]

theorem mem_forbidden_of_mem (q : ℕ) (t : ℝ) (B : List ℤ)
    (v : ℤ) (j : ℕ) (hv : v ∈ B) (hj : j ∈ badShifts q v t) :
    j ∈ forbiddenUnion q t B := by
  induction B with
  | nil => simp at hv
  | cons w ws ih =>
    simp only [forbiddenUnion, Finset.mem_union]
    rcases List.mem_cons.mp hv with h|h
    · subst w; exact Or.inl hj
    · exact Or.inr (ih h)

def SafeIntList (V : List ℤ) : Prop :=
  ∃ t : ℝ, ∀ v ∈ V, ∀ z : ℤ, (1:ℝ)/18 ≤ |(v:ℝ)*t-(z:ℝ)|

-- A base witness for the q-divisible group extends to all speeds
-- whenever the total number of forbidden shifts is smaller than q.
theorem modular_shift_budget (A B : List ℤ) (q c : ℕ) (t : ℝ)
    (hq : 0 < q) (hqc : q ≤ 9*c) (hbudget : c*B.length < q)
    (hdiv : ∀ v ∈ A, (q:ℤ) ∣ v)
    (hcop : ∀ v ∈ B, IsCoprime v (q:ℤ))
    (hA : ∀ v ∈ A, ∀ z : ℤ, (1:ℝ)/18 ≤ |(v:ℝ)*t-(z:ℝ)|) :
    SafeIntList (A++B) := by
  classical
  have hcard := forbidden_count q c t B hq hqc hcop
  have hex : ∃ j ∈ Finset.range q, j ∉ forbiddenUnion q t B := by
    by_contra! h
    have hle := Finset.card_le_card (show Finset.range q ⊆ forbiddenUnion q t B from h)
    rw [Finset.card_range] at hle
    omega
  obtain ⟨j,hj,hgood⟩ := hex
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  refine ⟨t+(j:ℝ)/(q:ℝ), ?_⟩
  intro v hv z
  rcases List.mem_append.mp hv with ha|hb
  · obtain ⟨k,hk⟩ := hdiv v ha
    have hkR : (v:ℝ) = (q:ℝ)*(k:ℝ) := by exact_mod_cast hk
    have he : (v:ℝ)*(t+(j:ℝ)/(q:ℝ))-(z:ℝ) =
        (v:ℝ)*t-((z-k*(j:ℤ):ℤ):ℝ) := by
      push_cast
      rw [hkR]
      field_simp [ne_of_gt hqR] <;> ring
    rw [he]
    exact hA v ha _
  · by_contra! hn
    apply hgood
    apply mem_forbidden_of_mem q t B v j hb
    exact (mem_badShifts q v t j).mpr
      ⟨Finset.mem_range.mp hj, z, hn⟩

-- No lower-runner conjecture is required for a divisible group of size 2..9.
theorem waiting_time_modular_shift (v : ℤ) (vs B : List ℤ) (q c : ℕ)
    (hv : 0 < v) (hvs : ∀ w ∈ vs, 0 < w)
    (hmin : 2 ≤ (v::vs).length) (hmax : (v::vs).length ≤ 9)
    (hq : 0 < q) (hqc : q ≤ 9*c) (hbudget : c*B.length < q)
    (hdiv : ∀ w ∈ v::vs, (q:ℤ) ∣ w)
    (hcop : ∀ w ∈ B, IsCoprime w (q:ℤ)) :
    SafeIntList ((v::vs)++B) := by
  let rs := vs.map (fun w : ℤ => (w:ℝ))
  have hvR : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv
  have hrs : ∀ w ∈ rs, 0 < w := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact_mod_cast hvs u hu
  have hminR : 2 ≤ ((v:ℝ)::rs).length := by simpa [rs] using hmin
  obtain ⟨t,_,_,ht⟩ := runner_waiting_time_speeds (v:ℝ) rs 0 hvR hrs hminR
  apply modular_shift_budget (v::vs) B q c t hq hqc hbudget hdiv hcop
  intro w hw z
  have hm : (w:ℝ) ∈ (v:ℝ)::rs := by
    change (w:ℝ) ∈ (v::vs).map (fun u : ℤ => (u:ℝ))
    exact List.mem_map.mpr ⟨w,hw,rfl⟩
  have hN : (((v:ℝ)::rs).length:ℝ) ≤ 9 := by
    have hn : ((v:ℝ)::rs).length ≤ 9 := by simpa [rs] using hmax
    exact_mod_cast hn
  have hd : (1:ℝ)/18 ≤ 1/(2*(((v:ℝ)::rs).length:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(((v:ℝ)::rs).length:ℝ))).2
    linarith
  exact hd.trans (ht (w:ℝ) hm z).le

-- Example: nine divisible speeds, eight units, modulus 9.
theorem nine_divisible_mod9 (v : ℤ) (vs B : List ℤ)
    (hv : 0 < v) (hvs : ∀ w ∈ vs, 0 < w)
    (hA : (v::vs).length = 9) (hB : B.length = 8)
    (hdiv : ∀ w ∈ v::vs, (9:ℤ) ∣ w)
    (hcop : ∀ w ∈ B, IsCoprime w (9:ℤ)) :
    SafeIntList ((v::vs)++B) := by
  apply waiting_time_modular_shift v vs B 9 1 hv hvs
  · omega
  · omega
  · decide
  · decide
  · simp [hB]
  · exact hdiv
  · exact hcop

-- Exact obstruction to the single 342-point grid.
def obstructionSpeeds : List ℕ :=
  [1,15,21,22,39,51,55,59,67,74,79,123,138,141,150,159,162]

def gridBad (m a v : ℕ) : Bool :=
  decide (18*min ((a*v)%m) (m-(a*v)%m) < m)

theorem obstruction_grid : ∀ a : Fin 342,
    obstructionSpeeds.any (gridBad 342 a.val) = true := by
  decide +kernel

theorem obstruction_no19 : obstructionSpeeds.all (fun v => decide (v%19 ≠ 0)) = true := by
  decide +kernel

theorem obstruction_actual_safe : Safe18List obstructionSpeeds := by
  apply missing_divisor_witness obstructionSpeeds 4 (by decide) (by decide)
  intro v hv
  simp [obstructionSpeeds] at hv
  rcases hv with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst v <;> decide

end LonelyRunner18ShiftAttack

#print axioms LonelyRunner18ShiftAttack.bad_shift_count
#print axioms LonelyRunner18ShiftAttack.modular_shift_budget
#print axioms LonelyRunner18ShiftAttack.waiting_time_modular_shift
#print axioms LonelyRunner18ShiftAttack.nine_divisible_mod9
#print axioms LonelyRunner18ShiftAttack.obstruction_grid
#print axioms LonelyRunner18ShiftAttack.obstruction_actual_safe

namespace LonelyRunner18ShiftAttack

open LonelyRunner18Extensions

-- Algebraic bridge from the actual geometric covolume bound to the
-- previously verified integer budget. This is NOT a proof of the
-- Korkine-Zolotarev/covolume theorem itself.

theorem shape_single_scaled (M x : ℝ) (hM : 0 < M)
    (hx : 0 < x) (hxM : x ≤ M) :
    (31/20:ℝ)^17*x^2 < M^2*shapeQ (x/M)^17 := by
  have hu : 0 ≤ x/M := (div_pos hx hM).le
  have hu1 : x/M ≤ 1 := (div_le_iff₀ hM).2 (by linarith)
  have hb := shape_polynomial_bound (x/M) hu hu1
  have hm := mul_lt_mul_of_pos_left hb (by positivity : 0 < M^2)
  calc
    (31/20:ℝ)^17*x^2 = M^2*((31/20:ℝ)^17*(x/M)^2) := by
      field_simp [ne_of_gt hM] <;> ring
    _ < M^2*shapeQ (x/M)^17 := hm

theorem shapeQ_scaled_pos (M x : ℝ) (hM : 0 < M)
    (hx : 0 < x) (hxM : x ≤ M) : 0 < shapeQ (x/M) := by
  have hu : 0 < x/M := div_pos hx hM
  have hu1 : x/M ≤ 1 := (div_le_iff₀ hM).2 (by linarith)
  unfold shapeQ
  nlinarith [mul_nonneg hu.le (show 0 ≤ 2-x/M by linarith)]

theorem shape_prod_le (M : ℝ) (xs : List ℝ) (hM : 0 < M)
    (hx : ∀ x ∈ xs, 0 < x ∧ x ≤ M) :
    (31/20:ℝ)^(17*xs.length)*xs.prod^2 ≤
      (M^2)^xs.length*((xs.map (fun x => shapeQ (x/M))).prod)^17 := by
  induction xs with
  | nil => norm_num
  | cons x xs ih =>
    have hx0 := hx x (by simp)
    have h1 := shape_single_scaled M x hM hx0.1 hx0.2
    have h2 := ih (fun y hy => hx y (by simp [hy]))
    have hQ := shapeQ_scaled_pos M x hM hx0.1 hx0.2
    let C : ℝ := 31/20
    let R : ℝ := (xs.map (fun y => shapeQ (y/M))).prod
    change C^(17*(xs.length+1))*(x*xs.prod)^2 ≤
      (M^2)^(xs.length+1)*(shapeQ (x/M)*R)^17
    calc
      _ = (C^17*x^2)*(C^(17*xs.length)*xs.prod^2) := by
        rw [Nat.mul_succ, pow_add, mul_pow]
        ring
      _ ≤ (M^2*shapeQ (x/M)^17)*((M^2)^xs.length*R^17) := by
        apply mul_le_mul h1.le h2
        · positivity
        · positivity
      _ = _ := by rw [pow_succ, mul_pow]; ring

theorem positive_real_list_prod (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 < x) : 0 < xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    exact mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem shape_prod_strict (M x : ℝ) (xs : List ℝ) (hM : 0 < M)
    (hx : 0 < x ∧ x ≤ M)
    (hxs : ∀ y ∈ xs, 0 < y ∧ y ≤ M) :
    (31/20:ℝ)^(17*(x::xs).length)*(x::xs).prod^2 <
      (M^2)^(x::xs).length*
        (((x::xs).map (fun y => shapeQ (y/M))).prod)^17 := by
  have h1 := shape_single_scaled M x hM hx.1 hx.2
  have h2 := shape_prod_le M xs hM hxs
  have hQ := shapeQ_scaled_pos M x hM hx.1 hx.2
  have hp : 0 < xs.prod :=
    positive_real_list_prod xs (fun y hy => (hxs y hy).1)
  let C : ℝ := 31/20
  let R : ℝ := (xs.map (fun y => shapeQ (y/M))).prod
  change C^(17*(xs.length+1))*(x*xs.prod)^2 <
    (M^2)^(xs.length+1)*(shapeQ (x/M)*R)^17
  calc
    _ = (C^17*x^2)*(C^(17*xs.length)*xs.prod^2) := by
      rw [Nat.mul_succ, pow_add, mul_pow]
      ring
    _ < (M^2*shapeQ (x/M)^17)*(C^(17*xs.length)*xs.prod^2) := by
      apply mul_lt_mul_of_pos_right h1
      positivity
    _ ≤ (M^2*shapeQ (x/M)^17)*((M^2)^xs.length*R^17) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [pow_succ, mul_pow]; ring

-- M is one maximum speed, and xs contains the other sixteen speeds.
-- From Allikvere's geometric inequality K_17 * G <= 1 one obtains
-- hgeom below, since G >= M^2 * product_i shapeQ(v_i/M) over the
-- sixteen remaining coordinates. Here hgeom is explicitly assumed.
theorem flag_budget_from_max_shape (M : ℕ) (xs : List ℕ)
    (hM : 0 < M) (hlen : xs.length = 16)
    (hx : ∀ x ∈ xs, 0 < x ∧ x ≤ M)
    (hgeom : (flagNumerator:ℝ)*((M:ℝ)^2*
      (xs.map (fun v : ℕ => shapeQ ((v:ℝ)/(M:ℝ)))).prod) ≤
      (flagDenominator:ℝ)) : M*xs.prod < 10^299 := by
  let R : List ℝ := xs.map (fun v : ℕ => (v:ℝ))
  let m : ℝ := M
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hM
  have hR : ∀ x ∈ R, 0 < x ∧ x ≤ m := by
    intro x hxm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hxm
    dsimp [m]
    exact ⟨by exact_mod_cast (hx v hv).1, by exact_mod_cast (hx v hv).2⟩
  have hlenR : R.length = 16 := by simp [R,hlen]
  have hs : (31/20:ℝ)^272*R.prod^2 <
      (m^2)^16*((R.map (fun x => shapeQ (x/m))).prod)^17 := by
    cases hRlist : R with
    | nil => simp [hRlist] at hlenR
    | cons x ys =>
      have hb := shape_prod_strict m x ys hm
        (hR x (by simp [hRlist]))
        (fun y hy => hR y (by simp [hRlist,hy]))
      have hl : (x::ys).length = 16 := by simpa only [hRlist] using hlenR
      rw [hl] at hb
      norm_num only at hb
      simpa only [hRlist] using hb
  let G : ℝ := m^2*(R.map (fun x => shapeQ (x/m))).prod
  have hP : (31/20:ℝ)^272*(m*R.prod)^2 < G^17 := by
    have hb := mul_lt_mul_of_pos_left hs (by positivity : 0 < m^2)
    calc
      _ = m^2*((31/20:ℝ)^272*R.prod^2) := by ring
      _ < m^2*((m^2)^16*((R.map (fun x => shapeQ (x/m))).prod)^17) := hb
      _ = _ := by dsimp [G]; ring
  have hn : 0 < (flagNumerator:ℝ) := by norm_num [flagNumerator]
  have hd : 0 < (flagDenominator:ℝ) := by norm_num [flagDenominator]
  have hG : (flagNumerator:ℝ)*G ≤ (flagDenominator:ℝ) := by
    simpa only [G,m,R,List.map_map,Function.comp_def] using hgeom
  have hGP : 0 ≤ (flagNumerator:ℝ)*G := by
    -- Positivity follows directly from the positive factor product.
    have hprod : 0 < (R.map (fun x => shapeQ (x/m))).prod := by
      apply positive_real_list_prod
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact shapeQ_scaled_pos m x hm (hR x hx).1 (hR x hx).2
    exact (mul_pos hn (mul_pos (by positivity) hprod)).le
  have hpow := pow_le_pow_left₀ hGP hG 17
  have hb := mul_lt_mul_of_pos_left hP (by positivity : 0 < (flagNumerator:ℝ)^17)
  have hf : (flagNumerator:ℝ)^17*((31/20:ℝ)^272*(m*R.prod)^2) <
      (flagDenominator:ℝ)^17 := by
    apply hb.trans_le
    simpa only [mul_pow] using hpow
  have hprodcast : R.prod = (xs.prod:ℝ) := by
    simp [R]
  rw [hprodcast] at hf
  change (flagNumerator:ℝ)^17*((31/20:ℝ)^272*((M:ℝ)*(xs.prod:ℝ))^2) <
      (flagDenominator:ℝ)^17 at hf
  have hfinal : ((M*xs.prod:ℕ):ℝ)^2*(flagNumerator:ℝ)^17*31^272 <
      (flagDenominator:ℝ)^17*20^272 := by
    have hh := mul_lt_mul_of_pos_right hf (by positivity : 0 < (20:ℝ)^272)
    have hc : ((31/20:ℝ)^272)*20^272 = 31^272 := by
      rw [div_pow]
      field_simp
    calc
      _ = ((flagNumerator:ℝ)^17*((31/20:ℝ)^272*((M:ℝ)*(xs.prod:ℝ))^2))*20^272 := by
        push_cast
        rw [← hc]
        ring
      _ < _ := hh
  apply exact_flag_budget
  exact_mod_cast hfinal

end LonelyRunner18ShiftAttack

#print axioms LonelyRunner18ShiftAttack.shape_prod_strict
#print axioms LonelyRunner18ShiftAttack.flag_budget_from_max_shape
