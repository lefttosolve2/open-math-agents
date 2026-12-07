import OMAStatements.S_oeis_a222892

namespace OMA.A222892
open OMA.S_oeis_a222892 Finset PowerSeries
open scoped Classical

private abbrev Pr {n q : ℕ} (w : Cell n → Fin q) : Prop :=
  ∀ u v, Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 2 → w u ≠ w v
private abbrev Bd (n q : ℕ) := {w : Cell n → Fin q // Pr w}
private def pv (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩
private def ol (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩
private def extB {n q : ℕ} (w : Cell n → Fin q) (r : Fin 3 → Fin q) : Cell (n + 1) → Fin q :=
  fun (i, j) => Fin.lastCases (r j) (fun k => w (k, j)) i
private def fits {n q : ℕ} (w : Cell (n + 2) → Fin q) (f : Fin 3 → Fin q) : Prop :=
  f 0 ≠ f 2 ∧ f 0 ≠ w (pv n, 1) ∧ f 0 ≠ w (ol n, 0) ∧ f 2 ≠ w (pv n, 1) ∧ f 2 ≠ w (ol n, 2) ∧
  f 1 ≠ w (pv n, 0) ∧ f 1 ≠ w (pv n, 2) ∧ f 1 ≠ w (ol n, 1)

private lemma ext_iff {n q : ℕ} {w : Cell (n + 2) → Fin q} {f : Fin 3 → Fin q} :
    Pr (extB w f) ↔ Pr w ∧ fits w f := by
  have l2o (hf : fits w f) (i : Fin (n + 2)) (j k : Fin 3)
      (hd : Nat.dist (n + 2) i.val + Nat.dist j.val k.val = 2) : f j ≠ w (i, k) := by
    have := i.isLt; obtain ⟨_, _, _, _, _, _, _, _⟩ := hf
    have idx : i = ol n ∨ i = pv n := if e : i.val = n + 1 then Or.inr (Fin.ext e)
      else Or.inl (Fin.ext (by change (i : ℕ) = n; unfold Nat.dist at hd; omega))
    rcases idx with rfl | rfl <;> fin_cases j <;> fin_cases k <;>
      norm_num [Nat.dist, pv, ol] at hd <;> first | assumption | omega
  constructor
  · intro hw; refine ⟨fun ⟨i, j⟩ ⟨k, l⟩ h => by simpa [extB] using hw (i.castSucc, j) (k.castSucc, l) h, ?_⟩
    have old (i : Fin (n + 2)) (j k : Fin 3) (hd : Nat.dist (n + 2) i.val + Nat.dist j.val k.val = 2) :
        f j ≠ w (i, k) := by simpa [extB] using hw (Fin.last (n + 2), j) (i.castSucc, k) hd
    refine ⟨by simpa [extB] using hw (Fin.last (n + 2), 0) (Fin.last (n + 2), 2) (by simp [Nat.dist]),
      old _ _ _ ?_, old _ _ _ ?_, old _ _ _ ?_, old _ _ _ ?_, old _ _ _ ?_, old _ _ _ ?_, old _ _ _ ?_⟩
    all_goals simp [Nat.dist, pv, ol]
  · rintro ⟨hw, hf⟩ ⟨i, j⟩ ⟨v, k⟩ hd
    cases i using Fin.lastCases with
    | last => cases v using Fin.lastCases with
      | last =>
        have hjk : Nat.dist j.val k.val = 2 := by simpa [Nat.dist] using hd
        have hf1 := hf.1
        fin_cases j <;> fin_cases k <;> norm_num [Nat.dist] at hjk
        all_goals simp [extB]; first | exact hf1 | exact hf1.symm
      | cast v => simpa [extB] using l2o hf v j k hd
    | cast i => cases v using Fin.lastCases with
      | last =>
        have dh : Nat.dist (n + 2) i.val + Nat.dist k.val j.val = 2 := by
          change Nat.dist i.val (n + 2) + Nat.dist j.val k.val = 2 at hd
          rwa [Nat.dist_comm (n + 2) i.val, Nat.dist_comm k.val j.val]
        simpa [extB] using (l2o hf i k j dh).symm
      | cast v => simpa [extB] using hw (i, j) (v, k) hd

private lemma bSucc (n q : ℕ) :
    Nat.card (Bd (n + 3) q) = Nat.card (Bd (n + 2) q) * ((q - 3) * ((q - 2) ^ 2 - (q - 3))) := by
  let sp : Bd (n + 3) q ≃ ((b : Bd (n + 2) q) × {f : Fin 3 → Fin q // fits b.val f}) :=
    { toFun := fun b =>
        let w : Cell (n + 2) → Fin q := fun (i, j) => b.val (i.castSucc, j)
        let f : Fin 3 → Fin q := fun j => b.val (Fin.last (n + 2), j)
        have eq : extB w f = b.val := funext fun ⟨i, j⟩ => by cases i using Fin.lastCases <;> simp [extB, w, f]
        have g := ext_iff.mp (eq ▸ b.property)
        ⟨⟨w, g.1⟩, ⟨f, g.2⟩⟩
      invFun := fun ⟨b, f⟩ => ⟨extB b.val f.val, ext_iff.mpr ⟨b.property, f.property⟩⟩
      left_inv := fun b => Subtype.ext <| funext fun ⟨i, j⟩ => by cases i using Fin.lastCases <;> simp [extB]
      right_inv := fun ⟨b, f⟩ => Sigma.ext (Subtype.ext <| funext fun ⟨_, _⟩ => by simp [extB])
        ((Subtype.heq_iff_coe_eq fun _ => by simp [fits, extB]).mpr (funext fun _ => by simp [extB])) }
  let o2 (a b : Fin q) := (univ : Finset (Fin q)) \ {a, b}
  let o3 (a b c : Fin q) := (univ : Finset (Fin q)) \ {a, b, c}
  let pr (p a b : Fin q) := (o2 p a ×ˢ o2 p b).filter fun x => x.1 ≠ x.2
  have s2 {a b : Fin q} (h : a ≠ b) : (o2 a b).card = q - 2 := by simp [o2, card_sdiff_of_subset, h]
  have s3 {a b c : Fin q} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : (o3 a b c).card = q - 3 := by
    simp [o3, card_sdiff_of_subset, h1, h2, h3]
  have sp' {p a b : Fin q} (h1 : p ≠ a) (h2 : p ≠ b) (h3 : a ≠ b) : (pr p a b).card = (q - 2) ^ 2 - (q - 3) := by
    let s := o2 p a ×ˢ o2 p b
    have dg : s.filter (fun x => ¬x.1 ≠ x.2) = (o3 p a b).image fun x => (x, x) := by
      ext ⟨x, y⟩; simp [s, o2, o3]; aesop
    have h := s.card_filter_add_card_filter_not fun x => x.1 ≠ x.2
    rw [dg, card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e), s3 h1 h2 h3] at h
    change (pr p a b).card + (q - 3) = (o2 p a ×ˢ o2 p b).card at h
    rw [card_product, s2 h1, s2 h2, ← pow_two] at h; omega
  have fc (w : Bd (n + 2) q) : Nat.card {f : Fin 3 → Fin q // fits w.val f} = (q - 3) * ((q - 2) ^ 2 - (q - 3)) := by
    let bag := o3 (w.val (pv n, 0)) (w.val (pv n, 2)) (w.val (ol n, 1)) ×ˢ
      pr (w.val (pv n, 1)) (w.val (ol n, 0)) (w.val (ol n, 2))
    have rm (f : Fin 3 → Fin q) : (f 1, f 0, f 2) ∈ bag ↔ fits w.val f := by simp [bag, pr, o2, o3, fits]; tauto
    let re : {f : Fin 3 → Fin q // fits w.val f} ≃ ↥bag :=
      { toFun := fun f => ⟨(f.val 1, f.val 0, f.val 2), (rm _).mpr f.property⟩
        invFun := fun t => ⟨![t.val.2.1, t.val.1, t.val.2.2], (rm _).mp t.property⟩
        left_inv := fun f => Subtype.ext <| funext fun j => by fin_cases j <;> rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_congr re, Nat.card_eq_fintype_card, Fintype.card_coe, card_product,
      s3 (w.property _ _ ?_) (w.property _ _ ?_) (w.property _ _ ?_),
      sp' (w.property _ _ ?_) (w.property _ _ ?_) (w.property _ _ ?_)]
    all_goals simp [Nat.dist, pv, ol]
  rw [Nat.card_congr sp, Nat.card_sigma]; simp_rw [fc]; simp [Nat.card_eq_fintype_card]

private def tri {n q : ℕ} (w : Bd (n + 2) q) (i : Fin 2) : Fin 3 ↪ Fin q where
  toFun := ![w.val (i.castLE (by omega), 0), w.val (i.castLE (by omega), 2), w.val ((Fin.rev i).castLE (by omega), 1)]
  inj' := fun x y e => by fin_cases i <;> fin_cases x <;> fin_cases y <;> first | rfl | exact (w.prop _ _ rfl e).elim

private lemma b1 (q : ℕ) : Nat.card (Bd 1 q) = q ^ 2 * (q - 1) := by
  let ep (w : Bd 1 q) : Fin 2 ↪ Fin q :=
    ⟨![w.val (0, 0), w.val (0, 2)], fun i j e => by
      have ne := w.prop (0, 0) (0, 2) (by decide)
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim⟩
  let e1 : Bd 1 q ≃ Fin q × (Fin 2 ↪ Fin q) :=
    { toFun := fun w => (w.val (0, 1), ep w)
      invFun := fun t => ⟨fun x => ![t.2 0, t.1, t.2 1] x.2, by
        rintro ⟨i, j⟩ ⟨k, l⟩ d e
        have ne : t.2 0 ≠ t.2 1 := fun eq => (by decide : (0 : Fin 2) ≠ 1) (t.2.injective eq)
        fin_cases i; fin_cases k; fin_cases j <;> fin_cases l <;> first | exact ne e | exact ne e.symm | contradiction⟩
      left_inv := fun w => Subtype.ext <| funext fun ⟨i, j⟩ => by fin_cases i; fin_cases j <;> rfl
      right_inv := fun t => Prod.ext rfl (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl) }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  simp [Nat.descFactorial_succ, pow_two]; ring

private lemma b2 (q : ℕ) : Nat.card (Bd 2 q) = (q * (q - 1) * (q - 2)) ^ 2 := by
  let e2 : Bd 2 q ≃ (Fin 3 ↪ Fin q) × (Fin 3 ↪ Fin q) :=
    { toFun := fun w => (tri (n := 0) w 0, tri (n := 0) w 1)
      invFun := fun t => ⟨fun x => ![![t.1 0, t.2 2, t.1 1], ![t.2 0, t.1 2, t.2 1]] x.1 x.2, by
        rintro ⟨i, j⟩ ⟨k, l⟩ d e
        have ea (f : Fin 3 ↪ Fin q) {x y : Fin 3} (ne : x ≠ y) : f x ≠ f y := fun eq => ne (f.injective eq)
        fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
          first | exact ea t.1 (by decide) e | exact ea t.2 (by decide) e | contradiction⟩
      left_inv := fun w => Subtype.ext <| funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun t => Prod.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
        (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl) }
  rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  simp [Nat.descFactorial_succ, pow_two]; ring

private lemma bSmall (n q : ℕ) (hq : q < 3) : Nat.card (Bd (n + 2) q) = 0 := by
  have : IsEmpty (Bd (n + 2) q) := ⟨fun w => by
    have b := Fintype.card_le_of_injective _ (tri w 0).injective; simp only [Fintype.card_fin] at b; omega⟩
  simp

private def pos {n : ℕ} (x : Cell n) : ℕ := 3 * x.1.val + x.2.val
private abbrev Norm {n : ℕ} (w : Cell n → Fin 8) := ∀ u c, c < w u → ∃ v, pos v < pos u ∧ w v = c
private abbrev Used {n q : ℕ} (w : Cell n → Fin q) := Set.range w
private abbrev Pat (n : ℕ) := {g : Cell n → Fin 8 // valid g}

private lemma l2n (n : ℕ) (hn : 0 < n) : ∃ c : ℕ → ℕ,
    a n = ∑ k ∈ range 9, c k ∧ ∀ q ≤ 8, Nat.card (Bd n q) = ∑ k ∈ range 9, c k * q.descFactorial k := by
  have pInj : Function.Injective (@pos n) := fun ⟨i, j⟩ ⟨k, l⟩ eq => by
    change 3 * i.val + j.val = 3 * k.val + l.val at eq
    have := j.isLt; have := l.isLt
    have hi : i.val = k.val := by omega
    have hj : j.val = l.val := by omega
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  have nUniq {w g : Cell n → Fin 8} (nw : Norm w) (ng : Norm g) (sm : ∀ x y, w x = w y ↔ g x = g y) : w = g := by
    have all : ∀ i x, pos x = i → w x = g x := fun i => Nat.strong_induction_on i fun i ih x hx => by
      rcases lt_trichotomy (w x) (g x) with h | h | h
      · obtain ⟨y, hy, eq⟩ := ng x (w x) h
        exact (h.ne (eq.symm.trans ((sm y x).mp ((ih _ (hy.trans_eq hx) y rfl).trans eq)))).elim
      · exact h
      · obtain ⟨y, hy, eq⟩ := nw x (g x) h
        exact (h.ne (eq.symm.trans ((sm y x).mpr ((ih _ (hy.trans_eq hx) y rfl).symm.trans eq)))).elim
    exact funext fun x => all _ x rfl
  let paint (q : ℕ) (u : (p : Pat n) × (Used p.val ↪ Fin q)) : Bd n q :=
    ⟨fun x => u.2 ⟨u.1.val x, x, rfl⟩, fun x y hxy eq => u.1.prop.1 x y hxy (congrArg Subtype.val (u.2.injective eq))⟩
  have pBi (q : ℕ) (hq : q ≤ 8) : Function.Bijective (paint q) := by
    refine ⟨fun ⟨p, e⟩ ⟨r, f⟩ he => ?_, fun ⟨w, pr⟩ => ?_⟩
    · have atx (x : Cell n) : e ⟨p.val x, x, rfl⟩ = f ⟨r.val x, x, rfl⟩ := congrFun (congrArg Subtype.val he) x
      have sm (x y : Cell n) : p.val x = p.val y ↔ r.val x = r.val y :=
        ⟨fun h => congrArg Subtype.val (f.injective ((atx x).symm.trans ((congrArg e (Subtype.ext h)).trans (atx y)))),
         fun h => congrArg Subtype.val (e.injective ((atx x).trans ((congrArg f (Subtype.ext h)).trans (atx y).symm)))⟩
      have pr : p = r := Subtype.ext (nUniq p.prop.2 r.prop.2 sm); subst r
      have ef : e = f := DFunLike.ext _ _ fun c => by
        obtain ⟨x, hx⟩ := c.prop; exact (show (⟨p.val x, x, rfl⟩ : Used p.val) = c from Subtype.ext hx) ▸ atx x
      simp [ef]
    · have fex (c : Used w) : ∃ i, ∃ x, pos x = i ∧ w x = c.val := let ⟨x, hx⟩ := c.prop; ⟨pos x, x, rfl, hx⟩
      let fst (c : Used w) := Nat.find (fex c)
      have fAt (c : Used w) : ∃ x, pos x = fst c ∧ w x = c.val := Nat.find_spec (fex c)
      have fLe (x : Cell n) : fst ⟨w x, x, rfl⟩ ≤ pos x := Nat.find_min' (fex ⟨w x, x, rfl⟩) ⟨x, rfl, rfl⟩
      have fInj : Function.Injective fst := fun c d h => by
        obtain ⟨x, hx, wx⟩ := fAt c; obtain ⟨y, hy, wy⟩ := fAt d
        exact Subtype.ext (wx.symm.trans ((congrArg w (pInj (hx.trans (h.trans hy.symm)))).trans wy))
      let P : Finset ℕ := univ.image fst
      let rt (c : Used w) : P := ⟨fst c, mem_image.mpr ⟨c, mem_univ _, rfl⟩⟩
      let ord : Fin P.card ≃o P := P.orderIsoOfFin rfl
      let col (x : Cell n) : Used w := ⟨w x, x, rfl⟩
      have pc : P.card ≤ 8 := card_image_le.trans ((show Fintype.card (Used w) ≤ q by simpa using Fintype.card_le_of_injective (fun c : Used w => c.val) Subtype.val_injective).trans hq)
      let g (x : Cell n) := (ord.symm (rt (col x))).castLE pc
      have ng : Norm g := fun x c hc => by
        let i : Fin P.card := ⟨c.val, lt_trans hc (ord.symm (rt (col x))).isLt⟩
        have lt := ord.strictMono (show i < ord.symm (rt (col x)) from hc)
        rw [ord.apply_symm_apply] at lt
        obtain ⟨d, _, hd⟩ := mem_image.mp (ord i).property
        obtain ⟨y, hy, wy⟩ := fAt d
        refine ⟨y, hy ▸ (hd ▸ lt : fst d < fst (col x)) |>.trans_le (fLe x), Fin.ext ?_⟩
        change (ord.symm (rt (col y))).val = c.val
        rw [show col y = d from Subtype.ext wy, show rt d = ord i from Subtype.ext hd, ord.symm_apply_apply]
      have sm (x y : Cell n) : g x = g y ↔ w x = w y :=
        ⟨fun h => show (col x).val = (col y).val from congrArg Subtype.val (fInj (show fst (col x) = fst (col y) from congrArg Subtype.val (ord.symm.injective (show ord.symm (rt (col x)) = ord.symm (rt (col y)) from Fin.ext (congrArg (fun u : Fin 8 => u.val) h))))),
         fun h => by simp only [g, show col x = col y from Subtype.ext h]⟩
      let ch (c : Used g) : Cell n := Classical.choose c.prop
      have chs (c : Used g) : g (ch c) = c.val := Classical.choose_spec c.prop
      let e : Used g ↪ Fin q := ⟨fun c => w (ch c), fun c d eq =>
        Subtype.ext ((chs c).symm.trans (((sm _ _).mpr eq).trans (chs d)))⟩
      exact ⟨⟨⟨g, fun x y d eq => pr x y d ((sm x y).mp eq), ng⟩, e⟩,
        Subtype.ext <| funext fun x => (sm _ _).mp (chs ⟨g x, x, rfl⟩)⟩
  let k (p : Pat n) := Fintype.card (Used p.val)
  let c (j : ℕ) := (univ.filter fun p : Pat n => k p = j).card
  have ir (p : Pat n) (_ : p ∈ univ) : k p ∈ range 9 := by
    have h := Fintype.card_le_of_injective (fun c : Used p.val => c.val) Subtype.val_injective
    rw [Fintype.card_fin] at h; exact mem_range.mpr (Nat.lt_succ_of_le h)
  refine ⟨c, by simpa [a, hn.ne', c, Nat.card_eq_fintype_card] using (sum_fiberwise_of_maps_to ir fun _ : Pat n => (1 : ℕ)).symm, fun q hq => ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective (paint q) (pBi q hq)), Nat.card_sigma]
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]
  rw [← sum_fiberwise_of_maps_to ir fun p => q.descFactorial (k p)]
  exact sum_congr rfl fun j _ => sum_const_nat fun p hp => congrArg q.descFactorial (mem_filter.mp hp).2

private def tot (f : ℕ → ℕ) : ℕ :=
  14833 * f 0 + 14832 * f 1 + 7420 * f 2 + 2464 * f 3 + 630 * f 4 + 112 * f 5 + 28 * f 6 + 1 * f 8

end OMA.A222892

theorem OMA.solution : type_of% @OMA.S_oeis_a222892.main := by
  open OMA.A222892 OMA.S_oeis_a222892 Finset PowerSeries in
  let b (n q : ℕ) := Nat.card (Bd n q)
  have orb (n : ℕ) (hn : 0 < n) : 40320 * a n = tot (b n) := by
    obtain ⟨c, hc, hf⟩ := l2n n hn
    rw [hc, tot]; dsimp only [b]
    rw [hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide),
      hf 4 (by decide), hf 5 (by decide), hf 6 (by decide), hf 8 (by decide)]
    simp only [sum_range_succ, sum_range_zero]; norm_num [Nat.descFactorial]; ring
  have h1 : a 1 = 3 := by have := orb 1 (by decide); dsimp only [tot, b] at this; simp only [b1] at this; norm_num at this; omega
  have h2 : a 2 = 34 := by have := orb 2 (by decide); dsimp only [tot, b] at this; simp only [b2] at this; norm_num at this; omega
  have pw (q : ℕ) (t : ℕ) : Nat.card (Bd (t + 2) q) = (q * (q - 1) * (q - 2)) ^ 2 * ((q - 3) * ((q - 2) ^ 2 - (q - 3))) ^ t := by
    induction t with
    | zero => simpa using b2 q
    | succ t ih => rw [show t + 1 + 2 = t + 3 by omega, bSucc t q, ih, pow_succ]; ring
  have tl (t : ℕ) : a (t + 3) = 27 * 3 ^ t + 140 * 14 ^ t + 390 * 39 ^ t + 434 * 155 ^ t := by
    have h := orb (t + 3) (by omega); dsimp only [tot, b] at h
    rw [show t + 3 = (t + 1) + 2 from rfl] at h
    rw [bSmall (t + 1) 0 (by decide), bSmall (t + 1) 1 (by decide), bSmall (t + 1) 2 (by decide),
      pw 3 (t + 1), pw 4 (t + 1), pw 5 (t + 1), pw 6 (t + 1), pw 8 (t + 1)] at h
    norm_num [pow_succ] at h; linarith
  have rc (n : ℕ) (hn : 6 < n) : (a n : ℤ) = 211 * a (n - 1) - 9385 * a (n - 2) + 110913 * a (n - 3) - 253890 * a (n - 4) := by
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 7 := ⟨n - 7, by omega⟩
    rw [show t + 7 = t + 4 + 3 by omega, tl, show t + 4 + 3 - 1 = t + 3 + 3 by omega, tl,
      show t + 4 + 3 - 2 = t + 2 + 3 by omega, tl, show t + 4 + 3 - 3 = t + 1 + 3 by omega, tl,
      show t + 4 + 3 - 4 = t + 3 by omega, tl]
    push_cast; simp only [pow_succ]; ring
  refine ⟨rc, ?_, fun n h => ?_⟩
  · let F := PowerSeries.mk fun n => (a n : ℤ)
    change _ * F = _
    rw [show (1 - 3 * X) * (1 - 14 * X) * (1 - 39 * X) * (1 - 155 * X) * F =
        F - C (211 : ℤ) * (X ^ 1 * F) + C (9385 : ℤ) * (X ^ 2 * F) - C (110913 : ℤ) * (X ^ 3 * F) + C (253890 : ℤ) * (X ^ 4 * F) by norm_num; ring,
      show X * (3 - 599 * X + 21972 * X ^ 2 - 138229 * X ^ 3 - 495045 * X ^ 4 + 558558 * X ^ 5) =
        C (3 : ℤ) * X ^ 1 - C (599 : ℤ) * X ^ 2 + C (21972 : ℤ) * X ^ 3 - C (138229 : ℤ) * X ^ 4 - C (495045 : ℤ) * X ^ 5 + C (558558 : ℤ) * X ^ 6 by norm_num; ring]
    ext n; simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, F, coeff_mk]
    by_cases h : 6 < n
    · simp only [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n), if_pos (by omega : 3 ≤ n), if_pos (by omega : 4 ≤ n),
        if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2), if_neg (by omega : n ≠ 3),
        if_neg (by omega : n ≠ 4), if_neg (by omega : n ≠ 5), if_neg (by omega : n ≠ 6)]
      linarith [rc n h]
    · have h0 : a 0 = 0 := by simp [a]
      have h3 := tl 0; have h4 := tl 1; have h5 := tl 2; have h6 := tl 3
      norm_num at h3 h4 h5 h6
      interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6]
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
    rw [tl, show t + 3 - 1 = t + 2 by omega, show t + 3 - 2 = t + 1 by omega, show t + 3 - 3 = t by omega,
      show (14 : ℕ) = 2 * 7 by decide, show (155 : ℕ) = 5 * 31 by decide, mul_pow, mul_pow]
    simp only [pow_succ]; ring
