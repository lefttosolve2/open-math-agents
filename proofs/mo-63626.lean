import OMAStatements.S_mo_63626

open Filter OMA.S_mo_63626

lemma OMA.spreadIndependent {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin n), p.support.card ≤ 3 * S.card ∧ ∀ x ∈ S, p x ∉ S := by
  classical
  let P := p.support.powerset.filter (fun S => ∀ x ∈ S, p x ∉ S)
  have memP (S : Finset (Fin n)) : S ∈ P ↔ S ⊆ p.support ∧ ∀ x ∈ S, p x ∉ S := by
    simp [P]
  have neP : P.Nonempty := ⟨∅, (memP _).2 (by simp)⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image P Finset.card neP
  obtain ⟨hsub, hind⟩ := (memP _).1 hS
  refine ⟨S, ?_, hind⟩
  have hcover : p.support ⊆ S ∪ S.map p.toEmbedding ∪ S.map p.symm.toEmbedding := by
    intro x hx
    by_contra h
    simp only [Finset.mem_union, not_or] at h
    have hp : p x ∉ S := fun hx' => h.2 (Finset.mem_map.mpr ⟨p x, hx', p.symm_apply_apply x⟩)
    have hne : p x ≠ x := Equiv.Perm.mem_support.mp hx
    have hins : insert x S ∈ P := by
      apply (memP _).2
      refine ⟨Finset.insert_subset hx hsub, ?_⟩
      intro y hy hy'
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (Finset.mem_insert.mp hy').elim hne hp
      · rcases Finset.mem_insert.mp hy' with he | he
        · exact h.1.2 (Finset.mem_map.mpr ⟨y, hy, he⟩)
        · exact hind y hy he
    have hc := hmax (insert x S) hins
    rw [Finset.card_insert_of_notMem h.1.1] at hc
    omega
  calc
    p.support.card ≤ (S ∪ S.map p.toEmbedding ∪ S.map p.symm.toEmbedding).card :=
      Finset.card_le_card hcover
    _ ≤ (S ∪ S.map p.toEmbedding).card + (S.map p.symm.toEmbedding).card := Finset.card_union_le _ _
    _ ≤ 3 * S.card := by
      have hc := Finset.card_union_le S (S.map p.toEmbedding)
      simp only [Finset.card_map] at hc ⊢
      omega

lemma OMA.spreadSplit {G : Type*} [Group G] (a b c T U : G)
    (h : a * b * a⁻¹ * T = a * c * a⁻¹ * U) : a * (c⁻¹ * b) * a⁻¹ = U * T⁻¹ := by
  calc
    _ = (a * c * a⁻¹)⁻¹ * ((a * b * a⁻¹ * T) * T⁻¹) := by group
    _ = _ := by rw [h]; group

lemma OMA.spreadConjCard {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    (b⁻¹ * a).support.card = (a * b⁻¹).support.card := by
  have ht : b⁻¹ * (a * b⁻¹) * (b⁻¹)⁻¹ = b⁻¹ * a := by simp [mul_assoc]
  rw [← ht, Equiv.Perm.support_conj, Finset.card_map]

lemma OMA.spreadFiber {n l : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (h h' : Fin (l+1) → H) (S : Finset (Fin n))
    (hind : ∀ x ∈ S, ((h' 0 : Equiv.Perm (Fin n))⁻¹ * (h 0 : Equiv.Perm (Fin n))) x ∉ S) :
    Nat.card {g : Fin (l+1) → Equiv.Perm (Fin n) // conjugateProduct g h = conjugateProduct g h'} *
      S.card.factorial ≤ Nat.card (Fin (l+1) → Equiv.Perm (Fin n)) := by
  classical
  let G := Equiv.Perm (Fin n)
  let A := {g : Fin (l+1) → G // conjugateProduct g h = conjugateProduct g h'}
  let P := Equiv.Perm {x : Fin n // x ∈ S}
  let p : G := (h' 0 : G)⁻¹ * (h 0 : G)
  have hcard : Nat.card P = S.card.factorial := by
    simp [P, Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [← hcard, ← Nat.card_prod]
  let f : A × P → (Fin (l+1) → G) := fun a =>
    Fin.cons (a.1.val 0 * Equiv.Perm.ofSubtype a.2) (Fin.tail a.1.val)
  apply Nat.card_le_card_of_injective f
  rintro ⟨g, u⟩ ⟨k, v⟩ he
  have hzero : g.val 0 * Equiv.Perm.ofSubtype u = k.val 0 * Equiv.Perm.ofSubtype v := by
    simpa [f] using congrFun he (0 : Fin (l+1))
  have htail : Fin.tail g.val = Fin.tail k.val := by
    simpa [f] using congrArg (fun q : Fin (l+1) → G => Fin.tail q) he
  have hconj (q : A) : q.val 0 * p * (q.val 0)⁻¹ =
      conjugateProduct (Fin.tail q.val) (Fin.tail h') *
      (conjugateProduct (Fin.tail q.val) (Fin.tail h))⁻¹ := by
    have hq := q.property
    change conjugateProduct q.val h = conjugateProduct q.val h' at hq
    simp only [conjugateProduct, List.ofFn_succ, List.prod_cons] at hq
    exact OMA.spreadSplit (q.val 0) (h 0 : G) (h' 0 : G)
      (conjugateProduct (Fin.tail q.val) (Fin.tail h))
      (conjugateProduct (Fin.tail q.val) (Fin.tail h')) hq
  let r : G := g.val 0 * p * (g.val 0)⁻¹
  have hc : r = k.val 0 * p * (k.val 0)⁻¹ := (hconj g).trans (by rw [htail, ← hconj k])
  have hout (x : Fin n) (hx : x ∉ S) : g.val 0 x = k.val 0 x := by
    have ht := congrArg (fun t : G => t x) hzero
    change g.val 0 (Equiv.Perm.ofSubtype u x) = k.val 0 (Equiv.Perm.ofSubtype v x) at ht
    simpa only [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx] using ht
  have h0 : g.val 0 = k.val 0 := by
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ S
    · apply r.injective
      have hr (a : G) (ha : r = a * p * a⁻¹) : r (a x) = a (p x) := by
        rw [ha]
        change a (p (a.symm (a x))) = a (p x)
        rw [a.symm_apply_apply]
      rw [hr (g.val 0) rfl, hr (k.val 0) hc, hout _ (hind x hx)]
    · exact hout x hx
  have hgk : g = k := by
    apply Subtype.ext
    funext i
    exact Fin.cases h0 (fun j => congrFun htail j) i
  have huv : u = v := Equiv.Perm.ofSubtype_injective (by
    rw [h0] at hzero
    exact mul_left_cancel hzero)
  exact Prod.ext hgk huv

lemma OMA.spreadLargeFiber {n l : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (h h' : Fin (l+1) → H)
    (hm : (n : ℝ) / 10 ≤ (((h 0 : Equiv.Perm (Fin n)) * (h' 0 : Equiv.Perm (Fin n))⁻¹).support.card : ℝ)) :
    Nat.card {g : Fin (l+1) → Equiv.Perm (Fin n) // conjugateProduct g h = conjugateProduct g h'} *
      (n/30).factorial ≤ Nat.card (Fin (l+1) → Equiv.Perm (Fin n)) := by
  let p : Equiv.Perm (Fin n) := (h' 0 : Equiv.Perm (Fin n))⁻¹ * (h 0 : Equiv.Perm (Fin n))
  obtain ⟨S, hs, hind⟩ := OMA.spreadIndependent p
  have hp : (n : ℝ) / 10 ≤ (p.support.card : ℝ) := by
    simpa only [p, OMA.spreadConjCard] using hm
  have hp' : n ≤ 10 * p.support.card := by
    have hh : (n : ℝ) ≤ 10 * (p.support.card : ℝ) := by linarith
    exact_mod_cast hh
  have hS : n / 30 ≤ S.card := by omega
  exact (Nat.mul_le_mul_left _ (Nat.factorial_le hS)).trans (OMA.spreadFiber h h' S hind)

lemma OMA.spreadCount (n l : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :
    (badConjugators H (l+1)).ncard * (n/30).factorial ≤
      Nat.card H ^ (2 * (l+1)) * Nat.card (Fin (l+1) → Equiv.Perm (Fin n)) := by
  classical
  let I := (Fin (l+1) → H) × (Fin (l+1) → H)
  let G := Fin (l+1) → Equiv.Perm (Fin n)
  let E (a : I) := { g : G // conjugateProduct g a.1 = conjugateProduct g a.2 ∧
    (n : ℝ) / 10 ≤ (((a.1 0 : Equiv.Perm (Fin n)) * (a.2 0 : Equiv.Perm (Fin n))⁻¹).support.card : ℝ) }
  let K := (n/30).factorial
  have hb (g : badConjugators H (l+1)) : ∃ a : I, ∃ e : E a, e.val = g.val := by
    have ht := g.property
    change ¬ (∀ h h' : Fin (l+1) → H, conjugateProduct g.val h = conjugateProduct g.val h' →
      ∃ i : Fin (l+1), (((h i : Equiv.Perm (Fin n)) * (h' i : Equiv.Perm (Fin n))⁻¹).support.card : ℝ) < (n : ℝ) / 10) at ht
    push Not at ht
    obtain ⟨h, h', he, hs⟩ := ht
    exact ⟨(h,h'), ⟨g.val, he, hs 0⟩, rfl⟩
  let f : badConjugators H (l+1) → Sigma E := fun g =>
    ⟨(hb g).choose, (hb g).choose_spec.choose⟩
  have hfi : Function.Injective f := by
    intro g k he
    have hfval (g : badConjugators H (l+1)) : (f g).2.val = g.val :=
      (hb g).choose_spec.choose_spec
    apply Subtype.ext
    exact (hfval g).symm.trans ((congrArg (fun e : Sigma E => e.2.val) he).trans (hfval k))
  let : Fintype I := Fintype.ofFinite I
  have hc : Nat.card I = Nat.card H ^ (2*(l+1)) := by
    dsimp [I]
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add]
    congr 1
    omega
  have hE (a : I) : Nat.card (E a) * K ≤ Nat.card G := by
    by_cases ha : (n : ℝ) / 10 ≤ (((a.1 0 : Equiv.Perm (Fin n)) * (a.2 0 : Equiv.Perm (Fin n))⁻¹).support.card : ℝ)
    · refine le_trans (Nat.mul_le_mul_right K ?_) (OMA.spreadLargeFiber a.1 a.2 ha)
      let A := {g : G // conjugateProduct g a.1 = conjugateProduct g a.2}
      exact Nat.card_le_card_of_injective (fun e : E a => (⟨e.val, e.prop.1⟩ : A))
        (fun _ _ he => Subtype.ext (congrArg (fun x : A => x.val) he))
    · let : IsEmpty (E a) := ⟨fun e => ha e.prop.2⟩
      rw [Nat.card_of_isEmpty, zero_mul]
      exact Nat.zero_le _
  change Nat.card ↥(badConjugators H (l+1)) * K ≤ _
  calc
    _ ≤ Nat.card (Sigma E) * K := Nat.mul_le_mul_right K (Nat.card_le_card_of_injective f hfi)
    _ = ∑ a : I, Nat.card (E a) * K := by rw [Nat.card_sigma, Finset.sum_mul]
    _ ≤ ∑ _ : I, Nat.card G := Finset.sum_le_sum fun a _ => hE a
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, hc]
      rfl

lemma OMA.spreadFactorials (n : ℕ) (hn : 7200 ≤ n) :
    n.factorial ≤ (n / 30).factorial ^ 240 := by
  let k := n / 60
  have hk : 120 ≤ k := by dsimp [k]; omega
  have hn' : n ≤ 120 * k := by dsimp [k] at *; omega
  have hk2 : n ≤ k ^ 2 := hn'.trans (by simpa [pow_two] using Nat.mul_le_mul_right k hk)
  have hkf : k ^ k ≤ (n/30).factorial := by
    calc
      k ^ k ≤ (k+1)^k := Nat.pow_le_pow_left (by omega) _
      _ ≤ k.factorial * (k + 1) ^ k := by simpa using Nat.mul_le_mul_right ((k+1)^k) (Nat.factorial_pos k)
      _ ≤ (k+k).factorial := Nat.factorial_mul_pow_le_factorial
      _ ≤ (n/30).factorial := Nat.factorial_le (by dsimp [k]; omega)
  calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (k ^ 2) ^ (120 * k) := by
      calc
        n ^ n ≤ (k ^ 2) ^ n := Nat.pow_le_pow_left hk2 _
        _ ≤ (k ^ 2) ^ (120*k) := Nat.pow_le_pow_right (by positivity) hn'
    _ = (k ^ k) ^ 240 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ (n/30).factorial ^ 240 := Nat.pow_le_pow_left hkf _

lemma OMA.spreadPermCard (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

lemma OMA.spreadSmall (a b d : ℕ → ℕ) (ha : ∀ n, 0 < a n) (hd : ∀ n, 0 < d n) (m : ℕ) (hm : 0 < m)
    (hh : Tendsto (fun n => Real.log (a n : ℝ) / Real.log (n.factorial : ℝ)) atTop (nhds 0))
    (hb : ∀ n, (b n : ℝ) * ((n / 30).factorial : ℝ) ≤
      (a n : ℝ) ^ m * (d n : ℝ)) :
    Tendsto (fun n => (b n : ℝ) / (d n : ℝ)) atTop (nhds 0) := by
  have hc : (0 : ℝ) < 1 / (480 * (m : ℝ)) := by positivity
  have hsmall := hh.eventually (gt_mem_nhds hc)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / ε^2 < (N : ℝ) := exists_nat_gt _
  have hlarge : ∀ᶠ n : ℕ in atTop, max 7200 (30 * N) ≤ n := eventually_ge_atTop _
  rw [eventually_atTop] at hsmall hlarge
  obtain ⟨N₁, h₁⟩ := hsmall
  obtain ⟨N₂, h₂⟩ := hlarge
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn₁ := h₁ n ((le_max_left _ _).trans hn)
  have hn₂ := h₂ n ((le_max_right _ _).trans hn)
  have hn₀ : 7200 ≤ n := (le_max_left _ _).trans hn₂
  let K : ℝ := (n/30).factorial
  let F : ℝ := n.factorial
  let A : ℝ := a n
  let D : ℝ := d n
  have hK : 0 < K := by dsimp [K]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hA : 0 < A := by dsimp [A]; exact_mod_cast ha n
  have hD : 0 < D := by dsimp [D]; exact_mod_cast hd n
  have hlogF : 0 < Real.log F := Real.log_pos (show 1 < F by
    dsimp [F]
    have := Nat.self_le_factorial n
    exact_mod_cast (show 1 < n.factorial by omega))
  have hFbound : F ≤ K ^ 240 := by dsimp [F, K]; exact_mod_cast OMA.spreadFactorials n hn₀
  change Real.log A / Real.log F < 1 / (480 * (m : ℝ)) at hn₁
  have hlog := (div_lt_div_iff₀ hlogF (by positivity : 0 < 480 * (m : ℝ))).mp hn₁
  have hlog' := Real.log_le_log hF hFbound
  rw [Real.log_pow] at hlog'
  norm_num at hlog'
  have hp : A ^ (2*m) ≤ K := by
    apply (Real.strictMonoOn_log.le_iff_le (show A^(2*m) ∈ Set.Ioi 0 by exact pow_pos hA _)
      (show K ∈ Set.Ioi 0 from hK)).mp
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hlog, hlog']
  let q : ℝ := (b n : ℝ) / D
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hD.le
  have hqK : q * K ≤ A ^ m := by
    change (b n : ℝ) / D * K ≤ A ^ m
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hD).mpr (hb n)
  have hq2 : q ^ 2 * K ≤ 1 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hq hK.le) hqK 2
    rw [← pow_mul, mul_comm m 2] at hsq
    have hh' : (q^2*K)*K ≤ 1*K := by
      calc
        (q^2*K)*K = (q*K)^2 := by ring
        _ ≤ A^(2*m) := hsq
        _ ≤ 1*K := by simpa using hp
    exact le_of_mul_le_mul_right hh' hK
  have hKN : (N : ℝ) ≤ K := by
    dsimp [K]
    exact_mod_cast (show N ≤ (n/30).factorial from
      (show N ≤ n/30 by have := (le_max_right 7200 (30*N)).trans hn₂; omega).trans (Nat.self_le_factorial _))
  have hδ : 1 < ε^2 * K := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp (hN.trans_le hKN) |>.trans_eq (mul_comm _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hq]
  change q < ε
  by_contra! h
  have hs : ε^2 * K ≤ q^2 * K := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le h 2) hK.le
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_63626.main := by
  intro H hh l hl
  cases l with
  | zero => omega
  | succ l =>
    refine OMA.spreadSmall (fun n => Nat.card (H n))
      (fun n => (badConjugators (H n) (l+1)).ncard)
      (fun n => Nat.card (Fin (l+1) → Equiv.Perm (Fin n)))
      (fun _ => Nat.card_pos) (fun _ => Nat.card_pos) (2*(l+1)) (by omega) ?_ ?_
    · simpa only [OMA.spreadPermCard] using hh
    · intro n
      exact_mod_cast OMA.spreadCount n l (H n)
