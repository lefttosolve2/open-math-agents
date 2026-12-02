import OMAStatements.S_mo_245144

open Finset
open scoped Pointwise

namespace OMA.Mo245144

lemma select_colors {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (a : ι → α) (S : Finset ι) (k r : ℕ)
    (hk : 0 < k) (hsmall : (r - 1) * k < S.card) (hlarge : S.card < (r + 1) * k)
    (hcap : ∀ x, (S.filter fun i => a i = x).card ≤ k) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card = r ∧ Set.InjOn a T ∧
      ∀ x, ((S \ T).filter fun i => a i = x).card ≤ k - 1 := by
  classical
  let A := S.image a
  let F := fun x => S.filter fun i => a i = x
  let H := A.filter fun x => (F x).card = k
  have hA : r ≤ A.card := by
    have h := calc
      S.card = ∑ x ∈ A, (F x).card := card_eq_sum_card_image a S
      _ ≤ ∑ _x ∈ A, k := sum_le_sum fun x _ => hcap x
      _ = A.card * k := by simp
    by_contra! hn
    exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_right k (by omega)))) hsmall
  have hH : H.card ≤ r := by
    have h := calc
      H.card * k = ∑ x ∈ H, (F x).card := by
        symm
        exact sum_const_nat fun x hx => (mem_filter.mp hx).2
      _ = (S.filter fun i => a i ∈ H).card := sum_card_fiberwise_eq_card_filter S H a
      _ ≤ S.card := card_le_card (filter_subset _ _)
    by_contra! hn
    exact (not_lt_of_ge ((Nat.mul_le_mul_right k (show r + 1 ≤ H.card by omega)).trans h))
      hlarge
  obtain ⟨B, hHB, hBA, hB⟩ := exists_subsuperset_card_eq (filter_subset _ _) hH hA
  have preimage (x : B) : ∃ i ∈ S, a i = x := mem_image.mp (hBA x.property)
  let rep (x : B) := Classical.choose (preimage x)
  have hrep (x : B) : rep x ∈ S ∧ a (rep x) = x := Classical.choose_spec (preimage x)
  have hrep_inj : Function.Injective rep := by
    intro x y h
    apply Subtype.ext
    rw [← (hrep x).2, ← (hrep y).2, h]
  let T := B.attach.image rep
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact (hrep x).1
  · rw [card_image_of_injective _ hrep_inj, card_attach, hB]
  · intro i hi j hj he
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    obtain ⟨y, _, rfl⟩ := mem_image.mp hj
    rw [(hrep x).2, (hrep y).2] at he
    exact congrArg rep (Subtype.ext he)
  · intro x
    let G := (S \ T).filter fun i => a i = x
    have hsub : G ⊆ F x := by
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_sdiff.mp hi).1, he⟩
    change G.card ≤ k - 1
    by_contra! hn
    have hfull : (F x).card = k := by
      have := card_le_card hsub
      have : (F x).card ≤ k := hcap x
      omega
    have hxA : x ∈ A := by
      have hh : (F x).Nonempty := card_pos.mp (hfull ▸ hk)
      obtain ⟨i, hi⟩ := hh
      exact mem_image.mpr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
    let b : B := ⟨x, hHB (mem_filter.mpr ⟨hxA, hfull⟩)⟩
    have hi : rep b ∈ F x := mem_filter.mpr (hrep b)
    have hT : rep b ∈ T := mem_image_of_mem rep (mem_attach B b)
    have heq : G = F x := eq_of_subset_of_card_le hsub (by omega)
    have hiG : rep b ∈ G := heq ▸ hi
    exact (mem_sdiff.mp (mem_filter.mp hiG).1).2 hT

noncomputable def weighted {p k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ZMod p) (S : Finset ι) (w : Fin k → ZMod p) : Finset (ZMod p) := by
  classical
  exact ((univ : Finset (Fin k → ι)).filter fun f =>
    Function.Injective f ∧ ∀ j, f j ∈ S).image fun f => ∑ j, a (f j) * w j

lemma mem_weighted {p k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ZMod p} {S : Finset ι} {w : Fin k → ZMod p} {z : ZMod p} :
    z ∈ weighted a S w ↔
      ∃ f : Fin k → ι, Function.Injective f ∧ (∀ j, f j ∈ S) ∧
        (∑ j, a (f j) * w j) = z := by
  classical
  simp [weighted, and_assoc]

lemma cons_injective {ι : Type*} {k : ℕ} {f : Fin k → ι} {i : ι}
    (hf : Function.Injective f) (hi : ∀ j, i ≠ f j) :
    Function.Injective (Fin.cons i f) := by
  intro u v h
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v, rfl⟩
  · rfl
  · exact (hi v (by simpa using h)).elim
  · exact (hi u (by simpa using h.symm)).elim
  · exact congrArg Fin.succ (hf (by simpa using h))

lemma card_color_weight {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    {a : ι → ZMod p} {S : Finset ι} {w : ZMod p}
    (ha : Set.InjOn a S) (hw : w ≠ 0) :
    (S.image fun i => a i * w).card = S.card := by
  classical
  apply card_image_of_injOn
  intro i hi j hj h
  exact ha hi hj (mul_right_cancel₀ hw h)

lemma weighted_pairs {p : ℕ} (hp : p.Prime) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ZMod p) (k : ℕ) (S : Finset ι) (w : Fin k → ZMod p)
    (hw : ∀ j, w j ≠ 0) (hcard : S.card = 2 * k) (hkp : k + 1 ≤ p)
    (hcap : ∀ x, (S.filter fun i => a i = x).card ≤ k) :
    k + 1 ≤ (weighted a S w).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  induction k generalizing S with
  | zero =>
      apply card_pos.mpr
      exact ⟨0, mem_weighted.mpr ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩⟩
  | succ k ih =>
      obtain ⟨T, hTS, hT, hTinj, hrem⟩ :=
        select_colors a S (k + 1) 2 (by omega) (by omega) (by omega) hcap
      let U := T.image fun i => a i * w 0
      let V := weighted a (S \ T) fun j => w j.succ
      have hu : U.card = 2 := (card_color_weight hTinj (hw 0)).trans hT
      have hv : k + 1 ≤ V.card := ih (S \ T) (fun j => w j.succ)
        (fun j => hw j.succ) (by rw [card_sdiff_of_subset hTS, hcard, hT]; omega)
        (by omega) (by simpa using hrem)
      have hCD := ZMod.cauchy_davenport hp (s := U) (t := V)
        (card_pos.mp (by omega)) (card_pos.mp (by omega))
      have hsub : U + V ⊆ weighted a S w := by
        intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
        obtain ⟨f, hf, hfS, rfl⟩ := mem_weighted.mp hv
        refine mem_weighted.mpr ⟨Fin.cons i f, cons_injective hf ?_, ?_, ?_⟩
        · intro j h
          exact (mem_sdiff.mp (hfS j)).2 (h ▸ hi)
        · intro j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
          · simpa using hTS hi
          · simpa using (mem_sdiff.mp (hfS j)).1
        · simp [Fin.sum_univ_succ]
      have hle := card_le_card hsub
      omega

end OMA.Mo245144

open Finset Polynomial
open OMA.S_mo_245144

namespace OMA.Mo245144

lemma eval_reverse {p n : ℕ} (s : ZMod p) (b : Fin n → ZMod p) :
    evalCoeffs s (List.ofFn fun i => b i.rev) = ∑ i, b i * s ^ i.val := by
  induction n with
  | zero => simp [evalCoeffs]
  | succ n ih =>
      rw [List.ofFn_succ']
      simp only [evalCoeffs, Fin.rev_castSucc, Fin.rev_last, List.concat_eq_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change evalCoeffs s (List.ofFn fun i : Fin n => b i.rev.succ) * s + b 0 = _
      rw [ih (fun i => b i.succ), Fin.sum_univ_succ, Finset.sum_mul]
      simp [pow_succ, mul_assoc, add_comm]

lemma eval_perm_mem {p n : ℕ} (s : ZMod p) (b : Fin n → ZMod p)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i, b (σ i) * s ^ i.val) ∈ residues s (List.ofFn fun i => b i.rev) := by
  classical
  rw [← eval_reverse s fun i => b (σ i)]
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨_, List.mem_permutations.mpr ?_, rfl⟩
  have h := Equiv.Perm.ofFn_comp_perm (Fin.revPerm.trans (σ.trans Fin.revPerm))
    (fun i => b i.rev)
  simpa [Function.comp_def] using h

lemma exact_order {p n : ℕ} {s : ZMod p} (hs : HasExactOrder s n) :
    orderOf s = n := by
  apply le_antisymm (orderOf_le_of_pow_eq_one hs.1 hs.2.1)
  by_contra! h
  have hp : 0 < orderOf s := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hs.1, hs.2.1⟩).orderOf_pos
  exact hs.2.2 _ (mem_Ico.mpr ⟨hp, h⟩) (pow_orderOf_eq_one _)

lemma pow_fin_injective {p n : ℕ} {s : ZMod p} (h : orderOf s = n) :
    Function.Injective (fun i : Fin n => s ^ i.val) := by
  intro i j hij
  exact Fin.ext (pow_injOn_Iio_orderOf (h ▸ i.isLt) (h ▸ j.isLt) hij)

lemma scaled_sum_mem {p n : ℕ} {s : ZMod p} (hs : orderOf s = n) [NeZero n]
    (b : Fin n → ZMod p) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (∑ i, b (σ i) * s ^ i.val) * s ^ k.val ∈
      residues s (List.ofFn fun i => b i.rev) := by
  let τ := Equiv.addRight k
  have he : (∑ i, b (σ i) * s ^ i.val) * s ^ k.val =
      ∑ i, b ((τ.symm.trans σ) i) * s ^ i.val := by
    calc
      _ = ∑ i, (b (σ i) * s ^ i.val) * s ^ k.val := by rw [sum_mul]
      _ = ∑ i, b ((τ.symm.trans σ) (τ i)) * s ^ (τ i).val := by
        apply sum_congr rfl
        intro i _
        have hτ : s ^ (τ i).val = s ^ i.val * s ^ k.val := by
          change s ^ (i + k).val = _
          rw [Fin.val_add, ← pow_add]
          simpa only [hs] using pow_mod_orderOf s (i.val + k.val)
        simp [hτ, mul_assoc]
      _ = _ := Equiv.sum_comp τ (fun i => b ((τ.symm.trans σ) i) * s ^ i.val)
  rw [he]
  exact eval_perm_mem s b (τ.symm.trans σ)

lemma small_residues_power_eq {p n : ℕ} [Fact p.Prime] {s : ZMod p}
    (hs : HasExactOrder s n) (b : Fin n → ZMod p)
    (hcard : (residues s (List.ofFn fun i => b i.rev)).card ≤ n)
    (σ τ : Equiv.Perm (Fin n)) :
    (∑ i, b (σ i) * s ^ i.val) ^ n = (∑ i, b (τ i) * s ^ i.val) ^ n := by
  classical
  let : NeZero n := ⟨hs.1.ne'⟩
  let R := residues s (List.ofFn fun i => b i.rev)
  let v (ρ : Equiv.Perm (Fin n)) := ∑ i, b (ρ i) * s ^ i.val
  change v σ ^ n = v τ ^ n
  have horbit (ρ : Equiv.Perm (Fin n)) (hρ : v ρ ≠ 0) (y : ZMod p) (hy : y ∈ R) :
      y ^ n = v ρ ^ n := by
    let U := univ.image fun k : Fin n => v ρ * s ^ k.val
    have hU : U.card = n := by
      rw [card_image_of_injective]
      · simp
      · exact (mul_right_injective₀ hρ).comp (pow_fin_injective (exact_order hs))
    have hsub : U ⊆ R := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := mem_image.mp hz
      exact scaled_sum_mem (exact_order hs) b ρ k
    have hUR : U = R := eq_of_subset_of_card_le hsub (hU ▸ hcard)
    obtain ⟨k, _, hk⟩ := mem_image.mp (hUR.symm ▸ hy : y ∈ U)
    rw [← hk, mul_pow, pow_right_comm s k.val n, hs.2.1, one_pow, mul_one]
  by_cases hσ : v σ = 0
  · by_cases hτ : v τ = 0
    · rw [hσ, hτ]
    · exact horbit τ hτ _ (eval_perm_mem s b σ)
  · exact (horbit σ hσ _ (eval_perm_mem s b τ)).symm

lemma shift_power_roots {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hnp : n < p)
    {c d : ZMod p} (hcd : c ≠ d) (S : Finset (ZMod p))
    (h : ∀ z ∈ S, (z + c) ^ n = (z + d) ^ n) :
    S.card ≤ n - 1 := by
  classical
  let P : Polynomial (ZMod p) := (X + C c) ^ n - (X + C d) ^ n
  have hdegree : P.natDegree ≤ n - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    change ((X + C c) ^ n - (X + C d) ^ n).coeff j = _
    rw [coeff_sub, coeff_X_add_C_pow, coeff_X_add_C_pow]
    by_cases he : j = n
    · simp [he]
    · have hlt : n < j := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  have hne : P ≠ 0 := by
    have hc : P.coeff (n - 1) = (n : ZMod p) * (c - d) := by
      change ((X + C c) ^ n - (X + C d) ^ n).coeff (n - 1) = _
      have h1 : n - (n - 1) = 1 := by omega
      have hchoose : n.choose (n - 1) = n := by
        rw [← Nat.choose_symm (Nat.sub_le n 1), h1, Nat.choose_one_right]
      simp [coeff_sub, coeff_X_add_C_pow, h1, hchoose, sub_mul, mul_comm]
    intro he
    rw [he, coeff_zero, eq_comm, mul_eq_zero, ZMod.natCast_eq_zero_iff, sub_eq_zero] at hc
    exact hc.elim (fun hd => (not_le_of_gt hnp) (Nat.le_of_dvd hn hd)) hcd
  apply le_trans (card_le_degree_of_subset_roots (p := P) ?_) hdegree
  intro z hz
  apply (mem_roots hne).mpr
  have hz' := h z hz
  simp [P, IsRoot, hz']

end OMA.Mo245144
open scoped Pointwise
open Finset
open OMA.S_mo_245144

theorem OMA.solution : type_of% @OMA.S_mo_245144.main := by
  classical
  intro n p hn hp hdvd a s hcap hs
  let : Fact p.Prime := ⟨hp⟩
  have hnp : n < p := by
    have := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) hdvd
    omega
  have hs0 : s ≠ 0 := by
    intro h
    have := hs.2.1
    rw [h, zero_pow hs.1.ne'] at this
    exact zero_ne_one this
  have hs1 : s ≠ 1 := by
    have h := hs.2.2 1 (mem_Ico.mpr ⟨le_rfl, by omega⟩)
    simpa using h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  by_contra! hbad
  let S : Finset (Fin (2 * (k + 3) - 1)) := univ
  have hS : S.card = 2 * k + 5 := by simp [S]; omega
  obtain ⟨T, hTS, hT, hTinj, hTrem⟩ :=
    Mo245144.select_colors a S (k + 2) 3 (by omega) (by omega) (by omega) hcap
  obtain ⟨P, hPS, hP, hPinj, hPrem⟩ :=
    Mo245144.select_colors a (S \ T) (k + 1) 2 (by omega)
      (by rw [card_sdiff_of_subset hTS, hS, hT]; omega)
      (by rw [card_sdiff_of_subset hTS, hS, hT]; omega)
      (by simpa using hTrem)
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hP
  have hiP : i ∈ ({i, j} : Finset _) := by simp
  have hjP : j ∈ ({i, j} : Finset _) := by simp
  have hiaj : a i ≠ a j := fun h => hij (hPinj hiP hjP h)
  let U := T.image fun t => a t * s ^ 2
  let V := Mo245144.weighted a ((S \ T) \ {i,j}) fun l : Fin k => s ^ (l.val + 3)
  have hu : U.card = 3 := (Mo245144.card_color_weight hTinj (pow_ne_zero _ hs0)).trans hT
  have hv : k + 1 ≤ V.card := Mo245144.weighted_pairs hp a k _
    (fun l : Fin k => s ^ (l.val + 3)) (fun _ => pow_ne_zero _ hs0)
    (by rw [card_sdiff_of_subset hPS, card_sdiff_of_subset hTS, hS, hT, hP]; omega)
    (by omega) (by simpa using hPrem)
  have hCD := ZMod.cauchy_davenport hp (s := U) (t := V)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have hlarge : k + 3 ≤ (U + V).card := by omega
  let c := a i + a j * s
  let d := a j + a i * s
  have hcd : c ≠ d := by
    have hmul := mul_ne_zero (sub_ne_zero.mpr hiaj) (sub_ne_zero.mpr (Ne.symm hs1))
    intro he
    apply hmul
    dsimp [c, d] at he
    linear_combination he
  have hpow : ∀ z ∈ U + V, (z + c) ^ (k + 3) = (z + d) ^ (k + 3) := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    obtain ⟨g, hg, hgS, rfl⟩ := Mo245144.mem_weighted.mp hv
    let f : Fin (k + 3) → Fin (2 * (k + 3) - 1) := Fin.cons i (Fin.cons j (Fin.cons t g))
    have hit : i ≠ t := fun h => (mem_sdiff.mp (hPS hiP)).2 (h ▸ ht)
    have hjt : j ≠ t := fun h => (mem_sdiff.mp (hPS hjP)).2 (h ▸ ht)
    have hif : ∀ l, i ≠ g l := fun l h => (mem_sdiff.mp (hgS l)).2 (h ▸ hiP)
    have hjf : ∀ l, j ≠ g l := fun l h => (mem_sdiff.mp (hgS l)).2 (h ▸ hjP)
    have htf : ∀ l, t ≠ g l := fun l h =>
      (mem_sdiff.mp (mem_sdiff.mp (hgS l)).1).2 (h ▸ ht)
    have hf : Function.Injective f := by
      apply Mo245144.cons_injective
      · apply Mo245144.cons_injective
        · exact Mo245144.cons_injective hg htf
        · intro l
          rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
          · simpa using hjt
          · simpa using hjf l
      · intro l
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
        · simpa using hij
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
        · simpa using hit
        · simpa using hif l
    have hfr : Function.Injective (fun l => f (Fin.rev l)) := hf.comp Fin.revPerm.injective
    have hbound : (residues s (List.ofFn fun l => a (f l.rev))).card ≤ k + 3 := by
      have h := hbad _ hfr
      omega
    let e : Fin (k + 3) := (0 : Fin (k + 2)).succ
    let σ := Equiv.swap 0 e
    have hσ0 : σ 0 = e := Equiv.swap_apply_left _ _
    have hσ1 : σ e = 0 := Equiv.swap_apply_right _ _
    have hσtail (l : Fin (k + 1)) : σ l.succ.succ = l.succ.succ := by
      apply Equiv.swap_apply_of_ne_of_ne <;> intro he
      · have he' := congrArg Fin.val he
        simp at he'
      · have he' := congrArg Fin.val he
        simp [e] at he'
    have heval : (∑ l, a (f l) * s ^ l.val) =
        a t * s ^ 2 + (∑ l, a (g l) * s ^ (l.val + 3)) + c := by
      simp only [Fin.sum_univ_succ, f, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
        Fin.val_succ, zero_add, pow_zero, pow_one, mul_one, c]
      ring
    have heval' : (∑ l, a (f (σ l)) * s ^ l.val) =
        a t * s ^ 2 + (∑ l, a (g l) * s ^ (l.val + 3)) + d := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [hσ0, show σ (0 : Fin (k + 2)).succ = 0 from hσ1, hσtail, e, f,
        Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add,
        pow_zero, pow_one, mul_one, d]
      ring
    have hh := Mo245144.small_residues_power_eq hs (a ∘ f) hbound (Equiv.refl _) σ
    change (∑ l, a (f l) * s ^ l.val) ^ (k + 3) =
      (∑ l, a (f (σ l)) * s ^ l.val) ^ (k + 3) at hh
    rwa [heval, heval'] at hh
  have hsmall := Mo245144.shift_power_roots (show 0 < k + 3 by omega) hnp hcd _ hpow
  omega
