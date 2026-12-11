import OMAStatements.S_mo_209818

noncomputable section

open Polynomial OMA.S_mo_209818

private lemma interpolation {K I : Type} [Field K] [Fintype I] {m : ℕ}
    (A : Finset K) (r : K → Fin m → K) (d : I → ℕ) (a : I → Fin m → ℕ)
    (hcard : A.card < Fintype.card I) :
    ∃ c : I → K, c ≠ 0 ∧ interpolates A r d a c := by
  classical
  let weight (x : K) (i : I) := x ^ d i * ∏ j, r x j ^ a i j
  let L : (I → K) →ₗ[K] (A → K) :=
    { toFun := fun c x => ∑ i, c i * weight x i
      map_add' := by
        intro c c'
        ext x
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro k c
        ext x
        simp [Finset.mul_sum, mul_assoc] }
  have hn : ¬ Function.Injective L := by
    intro h
    have hd := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hd
    omega
  have hker : ¬ (∀ x ∈ L.ker, x = 0) :=
    fun h => hn (LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr h))
  push Not at hker
  obtain ⟨c, hL, hc⟩ := hker
  refine ⟨c, hc, fun x hx => ?_⟩
  have h := congrFun (LinearMap.mem_ker.mp hL) (⟨x, hx⟩ : A)
  simpa [L, weight, mul_assoc] using h

private lemma sum_deg {K I : Type} [Field K] [Fintype I]
    (d : I → ℕ) (c : I → K) {k : ℕ} (hk : 0 < k) (hd : ∀ i, d i < k)
    (s : Finset I) : (∑ i ∈ s, monomial (d i) (c i)).natDegree < k := by
  have h := natDegree_sum_le_of_forall_le s (fun i => monomial (d i) (c i))
    (n := k - 1) (fun i _ => (natDegree_monomial_le _).trans (by have := hd i; omega))
  omega

private lemma sum_coeff {K I : Type} [Field K] [Fintype I]
    (d w : I → ℕ) (c : I → K) (h : Function.Injective fun i => (d i, w i))
    (i : I) :
    (∑ j ∈ Finset.univ.filter (fun j => w j = w i), monomial (d j) (c j)).coeff
        (d i) = c i := by
  classical
  simp only [finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hw := (Finset.mem_filter.mp hj).2
    have hd : d j ≠ d i := fun hd => hji (h (Prod.ext hd hw))
    simp [hd]
  · simp

private lemma collapse_ne_zero {K I : Type} [Field K] [Fintype I]
    {m : ℕ} (E : K[X]) (d : I → ℕ) (a : I → Fin m → ℕ)
    (e : Fin m → ℕ) (c : I → K) (hc : c ≠ 0)
    (h : Function.Injective fun i => (d i, powerWeight (a i) e))
    (hd : ∀ i, d i < E.natDegree) :
    collapsed E d a e c ≠ 0 := by
  classical
  intro hz
  apply hc
  funext i
  let w (j : I) := powerWeight (a j) e
  have he := congrArg (fun p : (AdjoinRoot E)[X] => p.coeff (w i)) hz
  simp only [collapsed, finsetSum_coeff, coeff_monomial, coeff_zero] at he
  change (∑ j, if w j = w i then AdjoinRoot.mk E (monomial (d j) (c j)) else 0) = 0 at he
  rw [← Finset.sum_filter, ← map_sum, AdjoinRoot.mk_eq_zero] at he
  have hsum : (∑ j ∈ Finset.univ.filter (fun j => w j = w i),
      monomial (d j) (c j)) = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd he hn
    have := sum_deg d c (Nat.zero_lt_of_lt (hd i)) hd
      (Finset.univ.filter (fun j => w j = w i))
    omega
  simpa [hsum] using (sum_coeff d w c h i).symm

private lemma mk_mod {K : Type} [Field K] (E q : K[X]) :
    AdjoinRoot.mk E (q %ₘ E) = AdjoinRoot.mk E q := by
  have hE : AdjoinRoot.mk E E = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl E)
  rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, hE, zero_mul, sub_zero]

private lemma mk_representative {K : Type} [Field K] (E : K[X])
    (z : AdjoinRoot E) : AdjoinRoot.mk E (representative E z) = z := by
  rw [representative, mk_mod]
  exact Classical.choose_spec (AdjoinRoot.mk_surjective z)

private lemma curve_identity : CurveIdentity := by
  intro K _ E _ hEm m f e x j
  let q := f ^ e j
  let g := representative E ((AdjoinRoot.mk E f) ^ e j)
  change g.eval x = (q %ₘ E).eval x
  have hE : E ≠ 1 := (Fact.out : Irreducible E).not_isUnit ∘ (· ▸ isUnit_one)
  have hg : (g : K[X]).natDegree < E.natDegree := natDegree_modByMonic_lt _ hEm hE
  have hq : (q %ₘ E).natDegree < E.natDegree := natDegree_modByMonic_lt _ hEm hE
  have hdiv : E ∣ g - q %ₘ E := by
    apply AdjoinRoot.mk_eq_zero.mp
    dsimp only [g, q]
    rw [map_sub, mk_mod, mk_representative, map_pow, sub_self]
  have heq : g - q %ₘ E = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd hdiv hn
    have := (natDegree_sub_le g (q %ₘ E)).trans_lt (max_lt hg hq)
    omega
  rw [sub_eq_zero.mp heq]

private lemma card_roots_of_eval {K : Type} [Field K] (p : K[X]) (hp : p ≠ 0)
    (A : Finset K) (h : ∀ x ∈ A, p.eval x = 0) : A.card ≤ p.natDegree := by
  apply card_le_degree_of_subset_roots
  intro x hx
  exact (mem_roots hp).mpr (h x hx)

private lemma decoder : Decoder := by
  classical
  intro K I _ _ E _ hEm m D B A r d a e hcard hinj hd hwt hB
  obtain ⟨c, hc, hi⟩ := interpolation A r d a hcard
  have hcoll := collapse_ne_zero E d a e c hc hinj hd
  have hcollDegree : (collapsed E d a e c).natDegree ≤ B :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_monomial_le _).trans (hB i))
  have hE : E ≠ 1 := (Fact.out : Irreducible E).not_isUnit ∘ (· ▸ isUnit_one)
  have hroot : ∀ z, D < (agreements A r (encoded E e z)).card →
      (collapsed E d a e c).eval z = 0 := by
    intro z hz
    let g (j : Fin m) := representative E (z ^ e j)
    let p : K[X] := ∑ i, monomial (d i) (c i) * ∏ j, g j ^ a i j
    have hg (j : Fin m) : (g j).natDegree ≤ E.natDegree - 1 := by
      have hh := natDegree_modByMonic_lt
        (Classical.choose (AdjoinRoot.mk_surjective (z ^ e j))) hEm hE
      change (g j).natDegree < E.natDegree at hh
      omega
    have hpDegree : p.natDegree ≤ D := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply natDegree_mul_le.trans
      apply le_trans _ (hwt i)
      refine add_le_add (natDegree_monomial_le _) ((natDegree_prod_le _ _).trans ?_)
      exact Finset.sum_le_sum (fun j _ =>
        natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg j)))
    have hp_eval (x : K) (hx : x ∈ agreements A r (encoded E e z)) : p.eval x = 0 := by
      have hmem := Finset.mem_filter.mp hx
      simp only [p, eval_finsetSum, eval_mul, eval_monomial, eval_prod, eval_pow]
      simpa only [hmem.2, encoded, g] using hi x hmem.1
    have hp : p = 0 := by
      by_contra hn
      have := card_roots_of_eval p hn _ hp_eval
      omega
    have h := congrArg (AdjoinRoot.mk E) hp
    simp only [p, map_sum, map_mul, map_prod, map_pow, map_zero] at h
    simp only [g, mk_representative, ← pow_mul] at h
    have hexp (i : I) : (∏ j, z ^ (e j * a i j)) = z ^ powerWeight (a i) e := by
      simp only [powerWeight, mul_comm (a i _), Finset.prod_pow_eq_pow_sum]
    simpa only [collapsed, eval_finsetSum, eval_monomial, hexp] using h
  refine ⟨c, hc, hi, hcoll, hcollDegree, hroot, ?_⟩
  intro Z hZ
  exact (card_roots_of_eval _ hcoll Z (fun z hz => hroot z (hZ z hz))).trans hcollDegree

private lemma radixSplit (m h : ℕ) (f : Fin (m + 1) → ℕ) :
    powerWeight f (digitPowers h (m + 1)) =
      f 0 + h * powerWeight (fun j => f j.succ) (digitPowers h m) := by
  rw [powerWeight, Fin.sum_univ_succ, powerWeight, Finset.mul_sum]
  simp only [digitPowers, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

private lemma radix_encoding (m h : ℕ) (hh : 1 < h) :
    ∀ a b : Fin m → ℕ, (∀ j, a j < h) → (∀ j, b j < h) →
      powerWeight a (digitPowers h m) = powerWeight b (digitPowers h m) → a = b := by
  induction m with
  | zero =>
    intro a b _ _ _
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    intro a b ha hb he
    rw [radixSplit m h a, radixSplit m h b] at he
    have h0 : a 0 = b 0 := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] using
        congrArg (fun n : ℕ => n % h) he
    rw [h0] at he
    have htail := ih _ _ (fun j => ha j.succ) (fun j => hb j.succ)
      (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he))
    funext i
    exact Fin.cases h0 (fun j => congrFun htail j) i

private lemma radixAsDigits (m h : ℕ) (a : Fin m → ℕ) :
    powerWeight a (digitPowers h m) = Nat.ofDigits h (List.ofFn a) := by
  induction m with
  | zero => simp [powerWeight]
  | succ m ih => rw [radixSplit, List.ofFn_succ, Nat.ofDigits_cons, ih]

private lemma radix_decoder : RadixDecoder := by
  intro K I _ _ E _ hEm m D h A r d a hh hcard hinj ha hd hwt
  refine decoder K I E hEm m D (h ^ m - 1) A r d a (digitPowers h m) hcard ?_ hd hwt ?_
  · intro i j hij
    have hdegree : d i = d j := congrArg (fun p : ℕ × ℕ => p.1) hij
    have hexponent := congrArg (fun p : ℕ × ℕ => p.2) hij
    exact hinj (Prod.ext hdegree (radix_encoding m h hh _ _ (ha i) (ha j) hexponent))
  · intro i
    rw [radixAsDigits]
    have hlt := Nat.ofDigits_lt_base_pow_length hh (l := List.ofFn (a i)) (by
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ha i j)
    simp only [List.length_ofFn] at hlt
    omega

private lemma linearWeight {m : ℕ} (o : Option (Fin m)) (e : Fin m → ℕ) :
    powerWeight (linearMonomial o) e = o.elim 0 e := by
  classical
  cases o with
  | none => simp [powerWeight, linearMonomial]
  | some i =>
    unfold powerWeight
    rw [Finset.sum_eq_single i]
    · simp [linearMonomial]
    · intro j _ h
      simp [linearMonomial, Ne.symm h]
    · simp

private lemma consecutive_injective (m : ℕ) :
    Function.Injective (fun o : Option (Fin m) => o.elim 0 (consecutivePowers m)) := by
  intro a b h
  change a.elim 0 (consecutivePowers m) = b.elim 0 (consecutivePowers m) at h
  cases a <;> cases b <;> simp [consecutivePowers] at h ⊢
  exact Fin.ext h

private lemma consecutive_decoder : ConsecutiveDecoder := by
  intro K I _ _ E _ hEm m D A r d o hcard hinj hd hwt
  refine decoder K I E hEm m D m A r d (fun i => linearMonomial (o i))
    (consecutivePowers m) hcard ?_ hd ?_ ?_
  · intro a b h
    apply hinj
    have hdegree : d a = d b := congrArg (fun p : ℕ × ℕ => p.1) h
    refine Prod.ext hdegree ?_
    have hw := congrArg (fun p : ℕ × ℕ => p.2) h
    change powerWeight (linearMonomial (o a)) (consecutivePowers m) =
      powerWeight (linearMonomial (o b)) (consecutivePowers m) at hw
    rw [linearWeight, linearWeight] at hw
    exact consecutive_injective m hw
  · simpa only [linearWeight] using hwt
  · intro i
    rw [linearWeight]
    cases o i with
    | none => simp
    | some j => exact j.isLt

private lemma strict_gain : StrictGain := by
  let received (x : ZMod 7) (j : Fin 2) := if j = 0 then x ^ 3 else x ^ 5
  have hterm (x : ZMod 7) (i : Fin 7) :
      x ^ linearX i * (∏ j, received x j ^ linearY i j) = x ^ i.val := by
    rw [Fin.prod_univ_two]
    fin_cases i <;> simp [linearX, linearY, received] <;> ring
  constructor
  · refine ⟨received, fun c hc => ?_⟩
    let p : (ZMod 7)[X] := ∑ i : Fin 7, monomial i.val (c i)
    have hdeg : p.natDegree ≤ 6 := natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      (natDegree_monomial_le _).trans (by have := i.isLt; omega))
    have heval : ∀ x ∈ (Finset.univ : Finset (ZMod 7)), p.eval x = 0 := by
      intro x hx
      simpa only [p, eval_finsetSum, eval_monomial, ← hterm, ← mul_assoc] using hc x hx
    have hp : p = 0 := by
      by_contra hn
      have hh := card_roots_of_eval p hn Finset.univ heval
      simp only [Finset.card_univ, ZMod.card] at hh
      omega
    funext i
    have hh := congrArg (fun q : (ZMod 7)[X] => q.coeff i.val) hp
    simp only [p, finsetSum_coeff, coeff_monomial, coeff_zero] at hh
    rwa [Finset.sum_eq_single i, if_pos rfl] at hh
    · intro j _ hji
      exact if_neg (fun h => hji (Fin.ext h))
    · simp
  · intro E _ hEm hE r
    have hdim : (Finset.univ : Finset (ZMod 7)).card < Fintype.card (Fin 9) := by
      simp [ZMod.card]
    have hinj : Function.Injective
        (fun i => (radixX i, powerWeight (radixY i) (digitPowers 3 2))) := by
      decide
    have hd : ∀ i, radixX i < E.natDegree := by rw [hE]; decide
    have hwt : ∀ i, radixX i + powerWeight (radixY i) (fun _ => E.natDegree - 1) ≤ 2 := by
      rw [hE]
      decide
    have hbound : ∀ i, powerWeight (radixY i) (digitPowers 3 2) ≤ 6 := by decide
    obtain ⟨c, hcn, hi, hn, hdeg, _, hlist⟩ :=
      decoder (ZMod 7) (Fin 9) E hEm 2 2 6 Finset.univ r radixX radixY
        (digitPowers 3 2) hdim hinj hd hwt hbound
    exact ⟨c, hcn, hi, hn, hdeg, hlist⟩

theorem OMA.solution : type_of% @OMA.S_mo_209818.main :=
  ⟨decoder, radix_decoder, consecutive_decoder, by unfold ConsecutiveCollision; decide,
    curve_identity, strict_gain⟩
