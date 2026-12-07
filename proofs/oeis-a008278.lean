import OMAStatements.S_oeis_a008278

open scoped BigOperators
open Finset

namespace OMA.S_oeis_a008278

private abbrev Ex (n : ℕ) := ∀ i : Fin n, Fin (i.val + 1)
private def ev {n : ℕ} (f : Ex n) (i : Fin n) : ℕ := (f i).val
private def act {n : ℕ} (f : Ex n) : Finset (Fin n) := univ.filter fun i => ev f i ≠ 0
private def dst {n : ℕ} (f : Ex n) : Prop := Set.InjOn (ev f) (act f : Set (Fin n))
private def Cfg (n t : ℕ) := {f : Ex n // (act f).card = t ∧ dst f}
private noncomputable instance (n t : ℕ) : Fintype (Cfg n t) := by classical unfold Cfg; infer_instance
private def app {n : ℕ} (f : Ex n) (a : Fin (n + 1)) : Ex (n + 1) := @Fin.snoc n (fun i => Fin (i.val + 1)) f a
private def usd {n : ℕ} (f : Ex n) : Finset ℕ := (act f).image (ev f)
private def avl {n : ℕ} (f : Ex n) : Finset ℕ := Icc 1 n \ usd f

private lemma dst_iff {n : ℕ} {f : Ex n} :
    dst f ↔ ∀ i j : Fin n, ev f i ≠ 0 → ev f j ≠ 0 → ev f i = ev f j → i = j :=
  ⟨fun h i j hi hj he => h (by simp [act, hi]) (by simp [act, hj]) he,
   fun h i hi j hj he => h i j (by simpa [act] using hi) (by simpa [act] using hj) he⟩

private lemma card_act_app {n : ℕ} (f : Ex n) (a : Fin (n + 1)) :
    (act (app f a)).card = (act f).card + if a.val = 0 then 0 else 1 := by
  classical
  let old := (act f).map Fin.castSuccEmb
  have hn : Fin.last n ∉ old := fun h => by obtain ⟨i, _, hi⟩ := mem_map.mp h; exact Fin.castSucc_ne_last i hi
  have ha : act (app f a) = if a.val = 0 then old else insert (Fin.last n) old := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · by_cases h : a.val = 0
      · simp [h, act, ev, app, hn, Fin.val_eq_zero_iff.1 h]
      · simp [h, act, ev, app, hn, mt Fin.val_eq_zero_iff.2 h]
    · have hm : j.castSucc ∈ old ↔ j ∈ act f := mem_map' Fin.castSuccEmb
      by_cases h : a.val = 0 <;> simp [h, hm, act, ev, app, Fin.castSucc_ne_last]
  have ho : old.card = (act f).card := card_map _
  by_cases h : a.val = 0
  · rw [ha, if_pos h, if_pos h, ho, Nat.add_zero]
  · rw [ha, if_neg h, if_neg h, card_insert_of_notMem hn, ho]

private lemma dst_app {n : ℕ} (f : Ex n) (a : Fin (n + 1)) :
    dst (app f a) ↔ dst f ∧ (a.val ≠ 0 → a.val ∉ usd f) := by
  simp only [dst_iff, usd, mem_image, act, mem_filter, mem_univ, true_and, not_exists, not_and]
  constructor
  · intro h
    refine ⟨fun i j hi hj he => Fin.castSucc_injective n (h i.castSucc j.castSucc (by simpa [ev, app] using hi) (by simpa [ev, app] using hj) (by simpa [ev, app] using he)),
      fun ha i hi he => Fin.castSucc_ne_last i (h i.castSucc (Fin.last n) (by simpa [ev, app] using hi) (by simpa [ev, app] using ha) (by simpa [ev, app] using he))⟩
  · rintro ⟨hf, ha⟩ i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases (fun _ _ _ => rfl) (fun j h1 h2 he => ?_) j
      simp only [ev, app, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2 he; exact (ha h1 j h2 he.symm).elim
    · refine Fin.lastCases (fun h1 h2 he => ?_) (fun j hi hj he => ?_) j
      · simp only [ev, app, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2 he; exact (ha h2 i h1 he).elim
      · simp only [ev, app, Fin.snoc_castSucc] at hi hj he; exact congrArg Fin.castSucc (hf i j hi hj he)

private lemma cfg_cnt (n t : ℕ) (ht : t ≤ n) : Fintype.card (Cfg n t) = stirling2 n (n - t) := by
  classical
  have c0 (m : ℕ) : Fintype.card (Cfg m 0) = 1 := by
    let f : Ex m := fun _ => 0
    have ha : act f = ∅ := by ext i; simp [act, ev, f]
    let inh : Cfg m 0 := ⟨f, by simp [ha], dst_iff.mpr fun _ _ hi _ _ => (hi rfl).elim⟩
    let : Unique (Cfg m 0) := ⟨⟨inh⟩, fun g => Subtype.ext <| funext fun i => Fin.ext <| by
      change ev g.1 i = 0; by_contra hn
      exact notMem_empty i (card_eq_zero.mp g.2.1 ▸ (by simp [act, hn] : i ∈ act g.1))⟩
    exact Fintype.card_unique
  have cStep (m k : ℕ) : Fintype.card (Cfg (m + 1) (k + 1)) = Fintype.card (Cfg m (k + 1)) + (m - k) * Fintype.card (Cfg m k) := by
    let pE {f : Ex m} (a : ↥(avl f)) : Fin (m + 1) := ⟨a.val, Nat.lt_succ_of_le (mem_Icc.1 (mem_sdiff.1 a.2).1).2⟩
    have pN {f : Ex m} (a : ↥(avl f)) : (pE a).val ≠ 0 := Nat.ne_of_gt (mem_Icc.1 (mem_sdiff.1 a.2).1).1
    let exZ (f : Cfg m (k + 1)) : Cfg (m + 1) (k + 1) :=
      ⟨app f.1 0, by rw [card_act_app, if_pos (Fin.val_zero _), Nat.add_zero]; exact f.2.1, (dst_app _ _).2 ⟨f.2.2, fun h => (h (Fin.val_zero _)).elim⟩⟩
    let exP (f : Cfg m k) (a : ↥(avl f.1)) : Cfg (m + 1) (k + 1) :=
      ⟨app f.1 (pE a), by rw [card_act_app, if_neg (pN a), f.2.1], (dst_app _ _).2 ⟨f.2.2, fun _ => (mem_sdiff.1 a.2).2⟩⟩
    let eqv : (Cfg m (k + 1) ⊕ (Σ f : Cfg m k, ↥(avl f.1))) ≃ Cfg (m + 1) (k + 1) :=
      Equiv.ofBijective (Sum.elim exZ fun s => exP s.1 s.2) ⟨by
        intro x y h; rcases x with f | ⟨f, a⟩ <;> rcases y with g | ⟨g, b⟩ <;>
          (have hs := congrArg Subtype.val h; dsimp only [Sum.elim, exZ, exP, app] at hs)
        · exact congrArg Sum.inl (Subtype.ext (Fin.snoc_inj.mp hs).1)
        · exact (pN b (congrArg Fin.val (Fin.snoc_inj.mp hs).2).symm).elim
        · exact (pN a (congrArg Fin.val (Fin.snoc_inj.mp hs).2)).elim
        · have he := Fin.snoc_inj.mp hs
          have hf : f = g := Subtype.ext he.1; subst g
          have hab : a = b := Subtype.ext (congrArg Fin.val he.2); subst b; rfl,
        fun g => by
          let f : Ex m := fun i => g.1 i.castSucc; let a : Fin (m + 1) := g.1 (Fin.last m)
          have he : app f a = g.1 := Fin.snoc_init_self g.1
          have hd := (dst_app f a).1 (he.symm ▸ g.2.2)
          have hc : (act (app f a)).card = k + 1 := he.symm ▸ g.2.1; rw [card_act_app] at hc
          by_cases ha : a.val = 0
          · rw [if_pos ha, Nat.add_zero] at hc
            exact ⟨Sum.inl ⟨f, hc, hd.1⟩, Subtype.ext (by change app f 0 = g.1; rw [show (0 : Fin (m + 1)) = a from Fin.ext ha.symm, he])⟩
          · rw [if_neg ha] at hc
            let b : ↥(avl f) := ⟨a.val, mem_sdiff.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero ha, Nat.le_of_lt_succ a.isLt⟩, hd.2 ha⟩⟩
            exact ⟨Sum.inr ⟨⟨f, by omega, hd.1⟩, b⟩, Subtype.ext (by change app f (pE b) = g.1; rw [show pE b = a from Fin.ext rfl, he])⟩⟩
    have cAv (f : Cfg m k) : (avl f.1).card = m - k := by
      have hs : usd f.1 ⊆ Icc 1 m := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; have : ev f.1 i ≠ 0 := by simpa [act] using hi
        have : ev f.1 i < i.val + 1 := (f.1 i).isLt; exact mem_Icc.2 ⟨by omega, by omega⟩
      unfold avl; rw [card_sdiff_of_subset hs, show (usd f.1).card = k from (card_image_of_injOn f.2.2).trans f.2.1, Nat.card_Icc]; simp
    rw [Fintype.card_congr eqv.symm, Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_coe, cAv, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  have ls : ∀ a b, stirling2 a b = Nat.stirlingSecond a b := fun a => by
    induction a with | zero => intro b; cases b <;> rfl | succ a ih => intro b; cases b with | zero => rfl | succ b => simp only [stirling2, Nat.stirlingSecond_succ_succ, ih]
  induction n generalizing t with
  | zero =>
    obtain rfl : t = 0 := by omega
    rw [c0]; rfl
  | succ n ih =>
    cases t with
    | zero => rw [c0, Nat.sub_zero, ls, Nat.stirlingSecond_self]
    | succ t =>
      rw [cStep]; by_cases h : t < n
      · rw [ih (t + 1) (by omega), ih t (by omega), show n + 1 - (t + 1) = (n - (t + 1)) + 1 by omega,
          stirling2, ← show n - t = (n - (t + 1)) + 1 by omega, Nat.add_comm]
      · rw [show t = n by omega]
        have ce : Fintype.card (Cfg n (n + 1)) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun f => by
          have hle : (act f.1).card ≤ n := by simpa using card_le_card (subset_univ (act f.1))
          rw [f.2.1] at hle; omega⟩
        rw [ce, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.sub_self]; rfl

end OMA.S_oeis_a008278

theorem OMA.solution : type_of% @OMA.S_oeis_a008278.main := by
  classical
  open OMA.S_oeis_a008278 in
  intro n k hk hkn
  cases n with
  | zero => omega
  | succ m =>
    let pA (i : Fin (m + 1)) : ℕ := Nat.nth Nat.Prime (m - i.val)
    have pP (i : Fin (m + 1)) : Nat.Prime (pA i) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have pI : Function.Injective pA := fun i j h => by
      have := Nat.nth_injective Nat.infinite_setOfPred_prime h; have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
    let pPr (e : Fin (m + 1) → ℕ) : ℕ := ∏ i, pA i ^ e i
    have pNe (e : Fin (m + 1) → ℕ) : pPr e ≠ 0 := prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (pP i).ne_zero
    have hSp : superprimorial m = pPr Fin.val := by
      unfold superprimorial; dsimp only [pPr]
      have hi : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext i; simp only [mem_Icc, mem_insert]; omega
      calc (∏ i ∈ Icc 1 m, Nat.nth Nat.Prime (i - 1) ^ (m + 1 - i))
          = ∏ i ∈ Icc 1 (m + 1), Nat.nth Nat.Prime (i - 1) ^ (m + 1 - i) := by
            rw [hi, prod_insert (fun h => by have := (mem_Icc.mp h).2; omega), Nat.sub_self, pow_zero, one_mul]
        _ = ∏ i : Fin (m + 1), pA i ^ i.val := prod_bij (fun i hi => ⟨m + 1 - i, by have := (mem_Icc.mp hi).1; omega⟩)
            (fun _ _ => mem_univ _)
            (fun i hi j hj h => by have := mem_Icc.mp hi; have := mem_Icc.mp hj; have hv := congrArg Fin.val h; change m + 1 - i = m + 1 - j at hv; omega)
            (fun j _ => ⟨m + 1 - j.val, mem_Icc.mpr ⟨by have := j.isLt; omega, by omega⟩, Fin.ext (by have := j.isLt; change m + 1 - (m + 1 - j.val) = j.val; omega)⟩)
            (fun i hi => by have := mem_Icc.mp hi; change Nat.nth Nat.Prime (i - 1) ^ (m + 1 - i) = Nat.nth Nat.Prime (m - (m + 1 - i)) ^ (m + 1 - i); rw [show m - (m + 1 - i) = i - 1 by omega])
    have fPr (e : Fin (m + 1) → ℕ) (p : ℕ) : (pPr e).factorization p = ∑ i : Fin (m + 1), if p = pA i then e i else 0 := by
      rw [Nat.factorization_prod_apply fun i _ => pow_ne_zero (e i) (pP i).ne_zero]
      refine sum_congr rfl fun i _ => ?_; rw [(pP i).factorization_pow]
      by_cases hp : p = pA i
      · rw [hp, if_pos rfl, Finsupp.single_eq_same]
      · rw [if_neg hp, Finsupp.single_eq_of_ne hp]
    have fAt (e : Fin (m + 1) → ℕ) (i : Fin (m + 1)) : (pPr e).factorization (pA i) = e i := by
      rw [fPr, sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => if_neg fun he => hj (pI he.symm)), if_pos rfl]
    have fOut (e : Fin (m + 1) → ℕ) (p : ℕ) (hp : ∀ i, p ≠ pA i) : (pPr e).factorization p = 0 := by
      simp only [fPr, hp, if_false, sum_const_zero]
    have gIff {d : ℕ} {f : Ex (m + 1)} (hat : ∀ i, d.factorization (pA i) = ev f i)
        (hout : ∀ p, (∀ i, p ≠ pA i) → d.factorization p = 0) : Good (k - 1) d ↔ (act f).card = k - 1 ∧ dst f := by
      have hm (p : ℕ) : p ∈ d.primeFactors ↔ d.factorization p ≠ 0 := by simpa only [Nat.support_factorization] using Finsupp.mem_support_iff (f := d.factorization) (a := p)
      have him : d.primeFactors = (act f).image pA := by
        ext p; rw [mem_image]
        exact ⟨fun hp => by
            obtain ⟨i, rfl⟩ : ∃ i, pA i = p := by by_contra h; exact (hm p).1 hp (hout p fun i he => h ⟨i, he.symm⟩)
            exact ⟨i, by rw [act, mem_filter]; exact ⟨mem_univ _, hat i ▸ (hm _).1 hp⟩, rfl⟩,
          fun ⟨i, hi, e⟩ => by subst e; rw [hm, hat]; simpa [act] using hi⟩
      unfold Good; rw [him, card_image_of_injective _ pI, dst_iff]
      exact ⟨fun ⟨hc, hd⟩ => ⟨hc, fun i j hi hj he => pI (hd (by simp [← him, hm, hat, hi]) (by simp [← him, hm, hat, hj]) (by rw [hat, hat, he]))⟩,
        fun ⟨hc, hf⟩ => ⟨hc, fun p hp q hq he => by
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hp; obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
          rw [hat, hat] at he; exact congrArg pA (hf i j (by simpa [act] using hi) (by simpa [act] using hj) he)⟩⟩
    have hSn : superprimorial m ≠ 0 := hSp.symm ▸ pNe _
    let dOf (f : Cfg (m + 1) (k - 1)) : {d : ℕ // d ∣ superprimorial m ∧ Good (k - 1) d} :=
      ⟨pPr (ev f.1), (Nat.factorization_le_iff_dvd (pNe _) hSn).1 fun p => by
        rw [hSp]; by_cases hp : ∃ i, p = pA i
        · obtain ⟨i, rfl⟩ := hp; rw [fAt, fAt]; exact Nat.le_of_lt_succ (f.1 i).isLt
        · rw [fOut _ _ fun i he => hp ⟨i, he⟩]; exact Nat.zero_le _,
       (gIff (fAt _) (fOut _)).2 f.2⟩
    let eEq : Cfg (m + 1) (k - 1) ≃ {d : ℕ // d ∣ superprimorial m ∧ Good (k - 1) d} :=
      Equiv.ofBijective dOf ⟨fun f g h => Subtype.ext <| funext fun i => Fin.ext <| by
          have he := congrArg (fun d : {d : ℕ // d ∣ superprimorial m ∧ Good (k - 1) d} => d.1.factorization (pA i)) h
          change (pPr (ev f.1)).factorization (pA i) = (pPr (ev g.1)).factorization (pA i) at he
          rwa [fAt, fAt] at he,
        fun d => by
          have hd : d.1 ≠ 0 := ne_zero_of_dvd_ne_zero hSn d.2.1
          have hle := (Nat.factorization_le_iff_dvd hd hSn).2 d.2.1
          let f : Ex (m + 1) := fun i => ⟨d.1.factorization (pA i), Nat.lt_succ_of_le ((hle (pA i)).trans_eq (by rw [hSp, fAt]))⟩
          have hout (p : ℕ) (hp : ∀ i, p ≠ pA i) : d.1.factorization p = 0 :=
            Nat.eq_zero_of_le_zero ((hle p).trans_eq (by rw [hSp, fOut _ _ hp]))
          refine ⟨⟨f, (gIff (fun _ => rfl) hout).1 d.2.2⟩, Subtype.ext (Nat.eq_of_factorization_eq (pNe _) hd fun p => ?_)⟩
          by_cases hp : ∃ i, p = pA i
          · obtain ⟨i, rfl⟩ := hp; rw [fAt]; rfl
          · rw [fOut _ _ fun i he => hp ⟨i, he⟩, hout p fun i he => hp ⟨i, he⟩]⟩
    change Nat.card {d : ℕ // d ∣ superprimorial m ∧ Good (k - 1) d} = stirling2 (m + 1) (m + 1 - k + 1)
    rw [← Nat.card_congr eEq, Nat.card_eq_fintype_card, cfg_cnt _ _ (by omega), show m + 1 - (k - 1) = m + 1 - k + 1 by omega]
