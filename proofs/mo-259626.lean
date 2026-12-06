import OMAStatements.S_mo_259626

namespace OMA.X_mo_259626
open OMA.S_mo_259626 Finset

lemma ball_bound {k R : ℕ} {v : Fin k → ℤ} (hv : v ∈ ball k R) (i : Fin k) :
    -(R:ℤ) ≤ v i ∧ v i ≤ R := by
  unfold ball at hv
  simp only [mem_filter, Fintype.mem_piFinset, mem_Icc] at hv
  exact hv.1 i

lemma mem_ball_iff {k R : ℕ} (v : Fin k → ℤ) :
    v ∈ ball k R ↔ ∑ i, (v i)^2 ≤ (R:ℤ)^2 := by
  unfold ball
  simp only [mem_filter, Fintype.mem_piFinset, mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => ?_, h⟩
    have h1 : (v i)^2 ≤ ∑ i, (v i)^2 :=
      Finset.single_le_sum (f := fun i => (v i)^2) (fun i _ => sq_nonneg (v i)) (mem_univ i)
    have hR : (0:ℤ) ≤ R := by positivity
    exact abs_le_of_sq_le_sq' (by linarith) hR

lemma sum_update {k : ℕ} (v : Fin k → ℤ) (j : Fin k) (x : ℤ) :
    ∑ i, (Function.update v j x i)^2 = x^2 + ∑ i ∈ univ \ {j}, (v i)^2 := by
  rw [show x^2 + ∑ i ∈ univ \ {j}, (v i)^2 = _ from
    (sum_update_of_mem (mem_univ j) (fun i => (v i)^2) (x^2)).symm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma conv {k R : ℕ} {v : Fin k → ℤ} {j : Fin k} {t u : ℤ} (hv : v ∈ ball k R)
    (ht : Function.update v j t ∈ ball k R) (hu : min (v j) t ≤ u ∧ u ≤ max (v j) t) :
    Function.update v j u ∈ ball k R := by
  rw [mem_ball_iff, sum_update] at *
  have hv' : (v j)^2 + ∑ i ∈ univ \ {j}, (v i)^2 ≤ (R:ℤ)^2 := by
    rw [← sum_update, Function.update_eq_self]; exact hv
  have hsq : u^2 ≤ (v j)^2 ∨ u^2 ≤ t^2 := by
    rcases le_total (v j) t with h | h
    · rw [min_eq_left h, max_eq_right h] at hu
      by_cases h0 : 0 ≤ u
      · right; nlinarith
      · left; nlinarith
    · rw [min_eq_right h, max_eq_left h] at hu
      by_cases h0 : 0 ≤ u
      · left; nlinarith
      · right; nlinarith
  rcases hsq with h | h <;> linarith

lemma card_le {k R : ℕ} {U : Finset (Fin k → ℤ)} (j : Fin k) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hU : U ⊆ ball k R) (hE : ∀ v ∈ U, Function.update v j (v j + s) ∉ ball k R) :
    U.card ≤ (2*R+1)^(k-1) := by
  classical
  let box : Finset (Fin k → ℤ) :=
    Fintype.piFinset (fun i => if i = j then {0} else Icc (-(R:ℤ)) R)
  calc U.card ≤ box.card := by
        refine card_le_card_of_injOn (fun v => Function.update v j 0) ?_ ?_
        · intro v hv
          simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
            forall_const]
          intro i
          by_cases h : i = j
          · subst h; simp
          · have := ball_bound (hU hv) i
            simp [h, this.1, this.2]
        · intro v hv w hw hvw
          simp only at hvw
          have hw' : w = Function.update v j (w j) := by
            funext i
            by_cases h : i = j
            · subst h; simp
            · have := congrFun hvw i
              simp [h] at this
              simp [h, this]
          have hv' : v = Function.update w j (v j) := by
            funext i
            by_cases h : i = j
            · subst h; simp
            · have := congrFun hvw i
              simp [h] at this
              simp [h, this]
          by_contra hne
          have hjne : v j ≠ w j := by
            intro h; apply hne; rw [hw', ← h, Function.update_eq_self]
          have key : (min (v j) (w j) ≤ v j + s ∧ v j + s ≤ max (v j) (w j)) ∨
              (min (w j) (v j) ≤ w j + s ∧ w j + s ≤ max (w j) (v j)) := by
            rcases hs with rfl | rfl <;> omega
          rcases key with h | h
          · exact hE v hv (conv (hU hv) (by rw [← hw']; exact hU hw) h)
          · exact hE w hw (conv (hU hw) (by rw [← hv']; exact hU hv) h)
    _ = (2*R+1)^(k-1) := by
        simp only [box, Fintype.card_piFinset]
        rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
        simp only [if_pos, card_singleton, one_mul]
        rw [Finset.prod_congr rfl (g := fun _ => 2*R+1)]
        · simp
        · intro i hi
          rw [if_neg (ne_of_mem_erase hi)]
          simp
          omega


variable (q : ℕ)

def cls {k : ℕ} (v : Fin k → ℤ) : Fin k → ZMod q := fun j => (v j : ZMod q)

noncomputable def N [NeZero q] (k R : ℕ) (c : Fin k → ZMod q) : ℕ := by
  classical exact ((ball k R).filter (fun v => cls q v = c)).card

lemma cls_update {k : ℕ} (v : Fin k → ℤ) (j : Fin k) (x : ℤ) :
    cls q (Function.update v j x) = Function.update (cls q v) j (x : ZMod q) := by
  funext i
  by_cases h : i = j
  · subst h; simp [cls]
  · simp [cls, h]

lemma shift_half [NeZero q] {k R : ℕ} (c c' : Fin k → ZMod q) (j : Fin k) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hc : Function.update c j (c j + (s : ZMod q)) = c') :
    N q k R c ≤ N q k R c' + (2*R+1)^(k-1) := by
  classical
  unfold N
  rw [← card_filter_add_card_filter_not
    (p := fun v => Function.update v j (v j + s) ∈ ball k R)]
  refine add_le_add ?_ ?_
  · refine card_le_card_of_injOn (fun v => Function.update v j (v j + s)) ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨hv.2, ?_⟩
      rw [cls_update, ← hc, ← hv.1.2]
      push_cast
      simp [cls]
    · intro v _ w _ hvw
      funext i
      have := congrFun hvw i
      by_cases h : i = j
      · subst h; simpa using this
      · simpa [h] using this
  · exact card_le j s hs (fun v hv => (mem_filter.1 (mem_filter.1 hv).1).1)
      (fun v hv => (mem_filter.1 hv).2)

lemma shift [NeZero q] {k R : ℕ} (c : Fin k → ZMod q) (j : Fin k) :
    |(N q k R c : ℤ) - N q k R (Function.update c j (c j + 1))| ≤ ((2*R+1)^(k-1) : ℕ) := by
  have h1 := shift_half q (R := R) c (Function.update c j (c j + 1)) j 1 (Or.inl rfl) (by simp)
  have h2 := shift_half q (R := R) (Function.update c j (c j + 1)) c j (-1) (Or.inr rfl)
    (by funext i; by_cases h : i = j <;> simp [h])
  rw [abs_sub_le_iff]
  constructor <;> omega

lemma shiftm [NeZero q] {k R : ℕ} (c : Fin k → ZMod q) (j : Fin k) (m : ℕ) :
    |(N q k R c : ℤ) - N q k R (Function.update c j (c j + m))| ≤ m * ((2*R+1)^(k-1) : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := shift q (R := R) (Function.update c j (c j + m)) j
    simp only [Function.update_idem, Function.update_self] at this
    have e : c j + ((m + 1 : ℕ) : ZMod q) = c j + m + 1 := by push_cast; ring
    rw [e]
    calc _ ≤ |(N q k R c : ℤ) - N q k R (Function.update c j (c j + m))| +
          |(N q k R (Function.update c j (c j + m)) : ℤ) - N q k R (Function.update c j (c j + m + 1))| :=
          abs_sub_le _ _ _
      _ ≤ _ := by push_cast at ih this ⊢; linarith

lemma path [NeZero q] {k R : ℕ} (s : Finset (Fin k)) : ∀ c d : Fin k → ZMod q, (∀ j ∉ s, c j = d j) →
    |(N q k R c : ℤ) - N q k R d| ≤ s.card * ((q:ℤ) - 1) * ((2*R+1)^(k-1) : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro c d hcd
    have : c = d := funext fun j => hcd j (by simp)
    simp [this]
  | insert j s hj ih =>
    intro c d hcd
    set m := (d j - c j).val with hm
    have hmc : c j + (m : ZMod q) = d j := by simp [m]
    have h1 := shiftm q (R := R) c j m
    rw [hmc] at h1
    have h2 := ih (Function.update c j (d j)) d (by
      intro i hi
      by_cases h : i = j
      · subst h; simp
      · simp only [Function.update_apply, if_neg h]
        exact hcd i (by simp [h, hi]))
    have hmq : (m:ℤ) ≤ q - 1 := by
      have := ZMod.val_lt (d j - c j); omega
    rw [card_insert_of_notMem hj]
    have hB : (0:ℤ) ≤ ((2*R+1)^(k-1) : ℕ) := by positivity
    calc _ ≤ |(N q k R c : ℤ) - N q k R (Function.update c j (d j))| +
          |(N q k R (Function.update c j (d j)) : ℤ) - N q k R d| := abs_sub_le _ _ _
      _ ≤ _ := by push_cast at h1 h2 hB ⊢; nlinarith


lemma eval_mod {k : ℕ} [NeZero q] (P : MvPolynomial (Fin k) ℤ) (v : Fin k → ℤ) :
    MvPolynomial.eval v P % q = MvPolynomial.eval (fun j => ((cls q v j).val : ℤ)) P % q := by
  rw [← ZMod.intCast_eq_intCast_iff']
  have e1 := MvPolynomial.eval₂_comp_left (Int.castRingHom (ZMod q)) (RingHom.id ℤ) v P
  have e2 := MvPolynomial.eval₂_comp_left (Int.castRingHom (ZMod q)) (RingHom.id ℤ)
    (fun j => ((cls q v j).val : ℤ)) P
  have e3 : (Int.castRingHom (ZMod q)) ∘ v =
      (Int.castRingHom (ZMod q)) ∘ (fun j => ((cls q v j).val : ℤ)) := by
    funext j; simp [cls]
  change (Int.castRingHom (ZMod q)) (MvPolynomial.eval₂ (RingHom.id ℤ) v P) =
    (Int.castRingHom (ZMod q)) (MvPolynomial.eval₂ (RingHom.id ℤ) _ P)
  rw [e1, e2, e3]

theorem localBound : LocalBound := by
  intro k R q hk hq P S
  dsimp only
  have : NeZero q := ⟨hq.ne'⟩
  classical
  set B : ℕ := (2*R+1)^(k-1) with hB
  set G : Finset (Fin k → ZMod q) := univ.filter (fun c =>
    ∃ i ∈ S, MvPolynomial.eval (fun j => ((c j).val : ℤ)) P % q = i.val) with hG
  have hν : (univ.filter (fun v : Fin k → Fin q =>
      ∃ i ∈ S, MvPolynomial.eval (fun j => ((v j : ℕ) : ℤ)) P % q = i.val)).card = G.card := by
    symm
    refine card_nbij' (fun c j => ⟨(c j).val, ZMod.val_lt _⟩) (fun v j => ((v j : ℕ) : ZMod q))
      ?_ ?_ ?_ ?_
    · intro c hc; simpa [hG] using hc
    · intro v hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hG] at hv ⊢
      convert hv using 6
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt (v _).2]
    · intro c _; funext j; simp
    · intro v _; funext j; ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt (v j).2]
  have hgood : ∀ v : Fin k → ℤ, (∃ i ∈ S, MvPolynomial.eval v P % q = i.val) ↔ cls q v ∈ G := by
    intro v; rw [eval_mod q P v]; simp [hG]
  have hT : ((ball k R).card : ℤ) = ∑ c, (OMA.X_mo_259626.N q k R c : ℤ) := by
    rw [card_eq_sum_card_fiberwise (f := cls q) (t := univ) (by intro _ _; simp)]
    push_cast; rfl
  have hX : (((ball k R).filter (fun u => ∃ i ∈ S, MvPolynomial.eval u P % q = i.val)).card : ℤ)
      = ∑ c ∈ G, (OMA.X_mo_259626.N q k R c : ℤ) := by
    rw [filter_congr (fun v _ => hgood v)]
    rw [card_eq_sum_card_fiberwise (f := cls q) (t := G) (by intro v hv; simp at hv; exact hv.2)]
    push_cast
    refine sum_congr rfl fun c hc => ?_
    simp only [OMA.X_mo_259626.N, filter_filter]
    congr 2
    refine filter_congr fun v _ => ?_
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hc, h⟩
  have hcard : (univ : Finset (Fin k → ZMod q)).card = q^k := by simp
  set Gc := (univ : Finset (Fin k → ZMod q)) \ G with hGc
  have hcc : Gc.card + G.card = q^k := by
    rw [hGc, card_sdiff_add_card_eq_card (subset_univ _), hcard]
  have hsplit : ∑ c, (OMA.X_mo_259626.N q k R c : ℤ) =
      ∑ c ∈ Gc, (OMA.X_mo_259626.N q k R c : ℤ) + ∑ c ∈ G, (OMA.X_mo_259626.N q k R c : ℤ) :=
    (sum_sdiff (subset_univ G)).symm
  have hK : ∀ c d, |(OMA.X_mo_259626.N q k R c : ℤ) - OMA.X_mo_259626.N q k R d| ≤
      k * ((q:ℤ) - 1) * B := by
    intro c d
    have := path q (R := R) univ c d (by simp)
    simp only [card_univ, Fintype.card_fin] at this
    exact this
  have hD : ∑ c ∈ G, ∑ d ∈ Gc, ((OMA.X_mo_259626.N q k R c : ℤ) - OMA.X_mo_259626.N q k R d) =
      (Gc.card : ℤ) * ∑ c ∈ G, (OMA.X_mo_259626.N q k R c : ℤ) -
        (G.card : ℤ) * ∑ c ∈ Gc, (OMA.X_mo_259626.N q k R c : ℤ) := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
  have hbound : |∑ c ∈ G, ∑ d ∈ Gc, ((OMA.X_mo_259626.N q k R c : ℤ) - OMA.X_mo_259626.N q k R d)|
      ≤ G.card * Gc.card * (k * ((q:ℤ) - 1) * B) := by
    calc _ ≤ ∑ c ∈ G, |∑ d ∈ Gc, ((OMA.X_mo_259626.N q k R c : ℤ) - OMA.X_mo_259626.N q k R d)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ G, ∑ d ∈ Gc, |((OMA.X_mo_259626.N q k R c : ℤ) - OMA.X_mo_259626.N q k R d)| :=
          sum_le_sum fun c _ => abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ G, ∑ d ∈ Gc, (k * ((q:ℤ) - 1) * B) :=
          sum_le_sum fun c _ => sum_le_sum fun d _ => hK c d
      _ = _ := by simp [sum_const]; ring
  rw [hν, hX, hT, hsplit]
  have hmin : ((G.card : ℤ) * Gc.card) ≤ (q:ℤ)^k * ((min G.card (q^k - G.card) : ℕ) : ℤ) := by
    have e : q^k - G.card = Gc.card := by omega
    rw [e]
    have hq' : ((q:ℤ))^k = Gc.card + G.card := by exact_mod_cast hcc.symm
    rw [hq']
    rcases le_total G.card Gc.card with h | h
    · rw [min_eq_left h]; push_cast; nlinarith
    · rw [min_eq_right h]; push_cast; nlinarith
  have hq' : ((q:ℤ))^k = Gc.card + G.card := by exact_mod_cast hcc.symm
  have hKnn : (0:ℤ) ≤ k * ((q:ℤ) - 1) * B := by
    have h1 : (1:ℤ) ≤ q := by exact_mod_cast hq
    have h2 : (0:ℤ) ≤ B := by positivity
    have h3 : (0:ℤ) ≤ k := by positivity
    exact mul_nonneg (mul_nonneg h3 (by linarith)) h2
  have heq : (q:ℤ)^k * ∑ c ∈ G, (OMA.X_mo_259626.N q k R c : ℤ) - (G.card : ℤ) *
      (∑ c ∈ Gc, (OMA.X_mo_259626.N q k R c : ℤ) + ∑ c ∈ G, (OMA.X_mo_259626.N q k R c : ℤ)) =
      ∑ c ∈ G, ∑ d ∈ Gc, ((OMA.X_mo_259626.N q k R c : ℤ) - OMA.X_mo_259626.N q k R d) := by
    rw [hD, hq']; ring
  rw [heq]
  calc _ ≤ _ := hbound
    _ ≤ (q:ℤ)^k * ((min G.card (q^k - G.card) : ℕ) : ℤ) * (k * ((q:ℤ) - 1) * B) :=
        mul_le_mul_of_nonneg_right hmin hKnn
    _ = _ := by rw [hB]; push_cast; ring


lemma sq_dvd (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (x y : ℤ) (h : (p:ℤ) ∣ x^2 + y^2) :
    (p:ℤ)^2 ∣ x^2 + y^2 := by
  have := Fact.mk hp
  have hx : ((x^2 + y^2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hx
  have hy0 : (y : ZMod p) = 0 := by
    by_contra hy
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (x : ZMod p)) hy (by linear_combination hx) h3
  have hx0 : (x : ZMod p) = 0 := by
    rw [hy0] at hx; simpa using hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx0 hy0
  exact dvd_add (pow_dvd_pow_of_dvd hx0 2) (pow_dvd_pow_of_dvd hy0 2)

lemma gaps (L : ℕ) : ∃ N M : ℕ, 0 < M ∧ ∀ t : ℕ, ∀ i < L, ∀ x y : ℤ,
    ((N + t * M + i : ℕ) : ℤ) ≠ x^2 + y^2 := by
  induction L with
  | zero => exact ⟨0, 1, one_pos, fun t i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨N, M, hM, hN⟩ := ih
    obtain ⟨p, hpM, hp, hp3⟩ := Nat.forall_exists_prime_gt_and_zmodEq M (q := 4) (a := 3)
      (by norm_num) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    have h3 : p % 4 = 3 := by
      have := hp3; unfold Int.ModEq at this; omega
    have hcop : Nat.Coprime M (p^2) := by
      refine Nat.Coprime.pow_right 2 (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
      intro h; have := Nat.le_of_dvd hM h; omega
    have : NeZero (p^2) := ⟨by have := hp.pos; positivity⟩
    set u : ZMod (p^2) := ((p : ZMod (p^2)) - (N : ZMod (p^2)) - (L : ZMod (p^2))) * (M : ZMod (p^2))⁻¹ with hu
    have hinv := ZMod.coe_mul_inv_eq_one M hcop
    have hval : ((N + u.val * M + L : ℕ) : ZMod (p^2)) = p := by
      push_cast
      rw [ZMod.natCast_zmod_val, hu]
      linear_combination ((p : ZMod (p^2)) - (N : ZMod (p^2)) - (L : ZMod (p^2))) * hinv
    refine ⟨N + u.val * M, M * p^2, by have := hp.pos; positivity, ?_⟩
    intro t i hi x y hxy
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hN (u.val + t * p^2) i hi x y (by rw [← hxy]; push_cast; ring)
    · have hV : ((N + u.val * M + t * (M * p^2) + i : ℕ) : ZMod (p^2)) = p := by
        rw [← hval]; push_cast
        have : ((p : ZMod (p^2)))^2 = 0 := by exact_mod_cast ZMod.natCast_self (p^2)
        linear_combination (t * M : ZMod (p^2)) * this
      have hdiv : ((p^2 : ℕ) : ℤ) ∣ ((N + u.val * M + t * (M * p^2) + i : ℕ) : ℤ) - p := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hV ⊢; rw [hV]; ring
      push_cast at hdiv
      have hpdiv : (p:ℤ) ∣ x^2 + y^2 := by
        rw [← hxy]
        have h1 : (p:ℤ) ∣ (p:ℤ)^2 := dvd_pow_self _ two_ne_zero
        have := dvd_add (h1.trans hdiv) (dvd_refl (p:ℤ))
        simpa using this
      have hp2 := sq_dvd p hp h3 x y hpdiv
      rw [← hxy] at hp2
      have hpp : (p:ℤ)^2 ∣ (p:ℤ) := by
        have := dvd_sub hp2 hdiv
        simpa using this
      have : p^2 ∣ p := by exact_mod_cast hpp
      have := Nat.le_of_dvd hp.pos this
      have := hp.two_le
      nlinarith

theorem valueGaps : ValueGaps := by
  intro Lg Bg
  obtain ⟨N, M, hM, h⟩ := gaps Lg
  refine ⟨N + Bg * M, by nlinarith, ?_⟩
  intro i x y hxy
  apply h Bg i i.2 x y
  push_cast at hxy ⊢
  linarith

end OMA.X_mo_259626

theorem OMA.solution : type_of% @OMA.S_mo_259626.main :=
  ⟨OMA.X_mo_259626.localBound, OMA.X_mo_259626.valueGaps⟩
