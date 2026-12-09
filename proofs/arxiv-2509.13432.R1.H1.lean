import OMAReductions.R_arxiv_2509_13432_R1

-- Step arxiv-2509.13432.R1.H1: hypothesis H1 of reduction arxiv-2509.13432.R1
-- Credit: @aren209

private lemma nbr_card {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (hdeg : ∀ v, {u | edge v u}.ncard = 2) (v : Fin n) :
    (Finset.univ.filter (edge v ·)).card = 2 := by
  have h : ((Finset.univ.filter (edge v ·) : Finset (Fin n)) : Set (Fin n)) = {u | edge v u} := by
    ext u; simp
  rw [← Set.ncard_coe_finset, h, hdeg v]

private noncomputable def gNext {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (a b : Fin n) : Fin n :=
  if h : ((Finset.univ.filter (edge b ·)).erase a).Nonempty then h.choose else b

private lemma gNext_spec {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (hloops : ∀ v, ¬ edge v v) (hdeg : ∀ v, {u | edge v u}.ncard = 2)
    (hsym : ∀ v u, edge v u → edge u v) {a b : Fin n} (hab : edge a b) :
    edge b (gNext edge a b) ∧ gNext edge a b ≠ a ∧ gNext edge a b ≠ b := by
  let N := Finset.univ.filter (edge b ·)
  have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsym a b hab⟩
  have hsc : (N.erase a).card = 1 := by rw [Finset.card_erase_of_mem haN, nbr_card edge hdeg b]
  have hsne : (N.erase a).Nonempty := Finset.card_pos.mp (by omega)
  have hm : gNext edge a b ∈ N.erase a := by dsimp [gNext]; rw [dif_pos hsne]; exact hsne.choose_spec
  rcases Finset.mem_erase.mp hm with ⟨hna, hcN⟩
  have hbc : edge b (gNext edge a b) := (Finset.mem_filter.mp hcN).2
  exact ⟨hbc, hna, fun h => hloops b (by rwa [h] at hbc)⟩

private lemma gNext_inv {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (hloops : ∀ v, ¬ edge v v) (hdeg : ∀ v, {u | edge v u}.ncard = 2)
    (hsym : ∀ v u, edge v u → edge u v) {a b : Fin n} (hab : edge a b) :
    gNext edge (gNext edge a b) b = a := by
  have hs := gNext_spec edge hloops hdeg hsym hab
  let c := gNext edge a b
  let N := Finset.univ.filter (edge b ·)
  have hcN : c ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hs.1⟩
  have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsym a b hab⟩
  have hsc : (N.erase c).card = 1 := by rw [Finset.card_erase_of_mem hcN, nbr_card edge hdeg b]
  have hsne : (N.erase c).Nonempty := Finset.card_pos.mp (by omega)
  have hm1 : gNext edge c b ∈ N.erase c := by dsimp [gNext]; rw [dif_pos hsne]; exact hsne.choose_spec
  exact Finset.card_le_one.mp hsc.le _ hm1 _ (Finset.mem_erase.mpr ⟨hs.2.1.symm, haN⟩)

private lemma nbr_cases {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (hdeg : ∀ v, {u | edge v u}.ncard = 2) {v a b w : Fin n}
    (ha : edge v a) (hb : edge v b) (hab : a ≠ b) (hw : edge v w) : w = a ∨ w = b := by
  let N := Finset.univ.filter (edge v ·)
  have hsub : ({a, b} : Finset (Fin n)) ⊆ N := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  have heq : ({a, b} : Finset (Fin n)) = N :=
    Finset.eq_of_subset_of_card_le hsub (by rw [nbr_card edge hdeg v, Finset.card_pair hab])
  have hwN : w ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
  simpa using hwN

private noncomputable def walkPair {n : ℕ} (edge : Fin n → Fin n → Prop) [DecidableRel edge]
    (x0 x1 : Fin n) : ℕ → Fin n × Fin n
  | 0 => (x0, x1)
  | k + 1 => let p := walkPair edge x0 x1 k; (p.2, gNext edge p.1 p.2)

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1.H1 := by
  classical
  intro n hn edge hloops hconn _htrans hdeg _hw hsym
  let x0 : Fin n := ⟨0, hn⟩
  have hx0_ne : (Finset.univ.filter (edge x0 ·)).Nonempty :=
    Finset.card_pos.mp (by rw [nbr_card edge hdeg x0]; omega)
  let x1 : Fin n := hx0_ne.choose
  have hx01 : edge x0 x1 := (Finset.mem_filter.mp hx0_ne.choose_spec).2
  have hn3 : 3 ≤ n := by
    have hsub : Finset.univ.filter (edge x0 ·) ⊆ Finset.univ.erase x0 := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => hloops x0 (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
    have hle := Finset.card_le_card hsub
    rw [nbr_card edge hdeg x0, Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_fin] at hle
    omega
  let pair := walkPair edge x0 x1
  have hpe : ∀ k, edge (pair k).1 (pair k).2 := by
    intro k; induction k with
    | zero => exact hx01
    | succ k ih => exact (gNext_spec edge hloops hdeg hsym ih).1
  have hstep_inj : ∀ u v : Fin n × Fin n, edge u.1 u.2 → edge v.1 v.2 →
      (u.2, gNext edge u.1 u.2) = (v.2, gNext edge v.1 v.2) → u = v := by
    intro ⟨u1, u2⟩ ⟨v1, v2⟩ hu hv heq
    have h2 : u2 = v2 := congrArg Prod.fst heq
    subst h2
    dsimp at hu hv
    have hn' : gNext edge u1 u2 = gNext edge v1 u2 := congrArg Prod.snd heq
    exact Prod.ext (by rw [← gNext_inv edge hloops hdeg hsym hu, ← gNext_inv edge hloops hdeg hsym hv, hn']) rfl
  have hpshift : ∀ a b : ℕ, a < b → pair b = pair a → pair (b - a) = pair 0 := by
    intro a; induction a with
    | zero => intro b _ h; simpa using h
    | succ a ih =>
      intro b hab h
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have hp' : pair b' = pair a := hstep_inj _ _ (hpe b') (hpe a) h
      simpa [Nat.succ_sub_succ] using ih b' (by omega) hp'
  have hex_p : ∃ q : ℕ, 0 < q ∧ pair q = pair 0 := by
    let M := Fintype.card (Fin n × Fin n) + 1
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin M => pair i.1) (by simp [M])
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h
    · exact ⟨b.1 - a.1, Nat.sub_pos_of_lt h, hpshift a.1 b.1 h heq.symm⟩
    · exact ⟨a.1 - b.1, Nat.sub_pos_of_lt h, hpshift b.1 a.1 h heq⟩
  let p := Nat.find hex_p
  have hp_spec := Nat.find_spec hex_p
  have hp_pos : 0 < p := hp_spec.1
  have hp_min : ∀ q, 0 < q → q < p → pair q ≠ pair 0 := fun q hq1 hq2 hq =>
    Nat.find_min hex_p hq2 ⟨hq1, hq⟩
  let c : ℕ → Fin n := fun k => (pair k).1
  have hpp : ∀ k, pair (k + p) = pair k := by
    intro k; induction k with
    | zero => simpa using hp_spec.2
    | succ k ih =>
      rw [Nat.add_right_comm k 1 p]
      change ((pair (k + p)).2, gNext edge (pair (k + p)).1 (pair (k + p)).2) =
        ((pair k).2, gNext edge (pair k).1 (pair k).2)
      rw [ih]
  have hcp : ∀ k, c (k + p) = c k := fun k => congrArg Prod.fst (hpp k)
  have hcmod : ∀ k, c (k % p) = c k := by
    intro k
    have hd : ∀ q r, c (r + q * p) = c r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, ← add_assoc, hcp, ih]
    conv_rhs => rw [← Nat.mod_add_div k p, mul_comm]
    exact (hd (k / p) (k % p)).symm
  have hcsurj : ∀ y : Fin n, ∃ k : ℕ, c k = y := by
    intro y; have hy := hconn x0 y; induction hy with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rename_i u w; obtain ⟨k, rfl⟩ := ih
      let m := k + p
      have hm1 : m - 1 + 1 = m := by omega
      have he1 : edge (c m) (c (m - 1)) := hsym _ _ (hm1 ▸ hpe (m - 1))
      have he2 : edge (c m) (c (m + 1)) := hpe m
      have hne : c (m - 1) ≠ c (m + 1) := by
        have hsp := gNext_spec edge hloops hdeg hsym (hpe (m - 1))
        have hm2 : m + 1 = m - 1 + 2 := by omega
        have hc2 : c (m + 1) = gNext edge (pair (m - 1)).1 (pair (m - 1)).2 := by
          rw [hm2]; rfl
        rw [hc2]; exact hsp.2.1.symm
      rcases nbr_cases edge hdeg he1 he2 hne (hcp k ▸ hstep) with h | h
      · exact ⟨m - 1, h.symm⟩
      · exact ⟨m + 1, h.symm⟩
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  let c' : ZMod p → Fin n := fun z => c z.val
  have hcnat : ∀ k : ℕ, c' (k : ZMod p) = c k := fun k => by dsimp [c']; rw [ZMod.val_natCast, hcmod]
  have hcstep : ∀ z : ZMod p, edge (c' z) (c' (z + 1)) ∧
      c' (z + 1) = gNext edge (c' (z - 1)) (c' z) ∧
      c' (z - 1) = gNext edge (c' (z + 1)) (c' z) ∧ c' (z + 1) ≠ c' (z - 1) := by
    intro z; let m := (z - 1).val
    have hm1 : c' z = c (m + 1) := by
      rw [show z = ((m + 1 : ℕ) : ZMod p) by rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, sub_add_cancel], hcnat]
    have hm2 : c' (z + 1) = c (m + 2) := by
      rw [show z + 1 = ((m + 2 : ℕ) : ZMod p) by rw [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_zmod_val]; ring, hcnat]
    change _ ∧ _ ∧ c m = _ ∧ _; rw [hm1, hm2]
    exact ⟨hpe (m + 1), rfl, (gNext_inv edge hloops hdeg hsym (hpe m)).symm, (gNext_spec edge hloops hdeg hsym (hpe m)).2.1⟩
  have hcinj : Function.Injective c' := by
    intro a b hab; by_contra hne
    have hnb : edge (c' a) (c' (b + 1)) := hab ▸ (hcstep b).1
    have hst := hcstep a
    have hna : edge (c' a) (c' (a - 1)) := hsym _ _ (by have h := (hcstep (a - 1)).1; rwa [sub_add_cancel] at h)
    rcases nbr_cases edge hdeg hna hst.1 hst.2.2.2.symm hnb with h1 | h2
    · have hwalk : ∀ t : ℕ, c' (a + (t : ZMod p)) = c' (b - (t : ZMod p)) ∧
          c' (a + ((t + 1 : ℕ) : ZMod p)) = c' (b - ((t + 1 : ℕ) : ZMod p)) := by
        intro t; induction t with
        | zero =>
          refine ⟨by simpa using hab, ?_⟩
          rw [show a + ((0 + 1 : ℕ) : ZMod p) = a + 1 by simp, show b - ((0 + 1 : ℕ) : ZMod p) = b - 1 by simp]
          rw [hst.2.1, (hcstep b).2.2.1, hab, h1]
        | succ t ih =>
          refine ⟨ih.2, ?_⟩
          have ha2 : a + ((t + 1 + 1 : ℕ) : ZMod p) = (a + ((t + 1 : ℕ) : ZMod p)) + 1 := by push_cast; ring
          have ha0 : a + ((t + 1 : ℕ) : ZMod p) - 1 = a + (t : ZMod p) := by push_cast; ring
          have hb2 : b - ((t + 1 + 1 : ℕ) : ZMod p) = (b - ((t + 1 : ℕ) : ZMod p)) - 1 := by push_cast; ring
          have hb0 : b - ((t + 1 : ℕ) : ZMod p) + 1 = b - (t : ZMod p) := by push_cast; ring
          rw [ha2, hb2, (hcstep (a + ((t + 1 : ℕ) : ZMod p))).2.1,
            (hcstep (b - ((t + 1 : ℕ) : ZMod p))).2.2.1, ha0, hb0, ih.1, ih.2]
      let d := (b - a).val
      have hd_pos : 0 < d := Nat.pos_iff_ne_zero.mpr fun hd0 => hne <| sub_eq_zero.mp
        (by rw [← ZMod.natCast_zmod_val (b - a), show (b - a).val = 0 from hd0, Nat.cast_zero]) |>.symm
      have hd_lt : d < p := ZMod.val_lt (b - a)
      rcases Nat.even_or_odd' d with ⟨t, ht | ht⟩
      · have ht1 : 1 ≤ t := by omega
        have hd' : ((d : ℕ) : ZMod p) = b - a := ZMod.natCast_zmod_val (b - a)
        have hdt : (d : ZMod p) = 2 * (t : ZMod p) := by rw [ht]; push_cast; ring
        have heq1 : b - ((t - 1 : ℕ) : ZMod p) = (a + (t : ZMod p)) + 1 := by
          rw [Nat.cast_sub ht1, Nat.cast_one]; linear_combination -hd' + hdt
        have hleft : a + ((t - 1 : ℕ) : ZMod p) = (a + (t : ZMod p)) - 1 := by
          rw [Nat.cast_sub ht1, Nat.cast_one]; ring
        have hc2 := (hwalk (t - 1)).1; rw [hleft, heq1] at hc2
        exact (hcstep (a + (t : ZMod p))).2.2.2 hc2.symm
      · have hd' : ((d : ℕ) : ZMod p) = b - a := ZMod.natCast_zmod_val (b - a)
        have hdt : (d : ZMod p) = 2 * (t : ZMod p) + 1 := by rw [ht]; push_cast; ring
        have heq : b - (t : ZMod p) = (a + (t : ZMod p)) + 1 := by linear_combination -hd' + hdt
        have hc1 := (hwalk t).1; rw [heq] at hc1
        exact hloops (c' (a + (t : ZMod p))) (hc1 ▸ (hcstep (a + (t : ZMod p))).1)
    · have hp_ab : pair a.val = pair b.val := by
        have hfn : ∀ z : ZMod p, (pair z.val).2 = c' (z + 1) := fun z => by
          change c (z.val + 1) = c' (z + 1)
          rw [← hcnat (z.val + 1), Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        exact Prod.ext hab (hfn a |>.trans (h2.symm.trans (hfn b).symm))
      have hvn : a.val ≠ b.val := fun h => hne (by rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h])
      rcases lt_or_gt_of_ne hvn with h | h
      · exact hp_min (b.val - a.val) (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b))
          (hpshift a.val b.val h hp_ab.symm)
      · exact hp_min (a.val - b.val) (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))
          (hpshift b.val a.val h hp_ab)
  have hbij : Function.Bijective c' := ⟨hcinj, fun y => let ⟨k, hk⟩ := hcsurj y; ⟨(k : ZMod p), by rw [hcnat, hk]⟩⟩
  have hpn : p = n := by simpa [ZMod.card, Fintype.card_fin] using Fintype.card_of_bijective hbij
  let e : Fin n ≃ ZMod p := (Equiv.ofBijective c' hbij).symm
  have hel : ∀ z : ZMod p, e (c' z) = z := (Equiv.ofBijective c' hbij).left_inv
  have her : ∀ v : Fin n, c' (e v) = v := (Equiv.ofBijective c' hbij).right_inv
  let σ : Equiv.Perm (Fin n) := (e.trans (Equiv.addRight (1 : ZMod p))).trans e.symm
  have hσa : ∀ v : Fin n, σ v = c' (e v + 1) := fun _ => rfl
  have hσi : ∀ v : Fin n, σ⁻¹ v = c' (e v - 1) := fun v => by
    rw [Equiv.Perm.inv_eq_iff_eq, hσa, hel, sub_add_cancel, her]
  let F : Fin 2 → Equiv.Perm (Fin n) := fun i => if i = 0 then σ else σ⁻¹
  have hF0 : F 0 = σ := rfl
  have hF1 : F 1 = σ⁻¹ := if_neg (by decide)
  have hF_edge : ∀ v i, edge v (F i v) := by
    intro v i; fin_cases i
    · change edge v (F 0 v); rw [hF0, hσa]; simpa [her v] using (hcstep (e v)).1
    · change edge v (F 1 v); rw [hF1, hσi]
      have h := (hcstep (e v - 1)).1; rw [sub_add_cancel, her v] at h; exact hsym _ _ h
  have hσne : ∀ v : Fin n, σ v ≠ σ⁻¹ v := fun v => by rw [hσa, hσi]; exact (hcstep (e v)).2.2.2
  have hF_uniq : ∀ v u, edge v u → ∃! i, F i v = u := by
    intro v u huv
    rcases nbr_cases edge hdeg (hF_edge v 0) (hF_edge v 1) (by simpa [hF0, hF1] using hσne v) huv with h | h
    · refine ⟨0, h.symm, fun i hi => ?_⟩; fin_cases i
      · rfl
      · exfalso; exact hσne v (h.symm.trans (by change F 1 v = u at hi; rw [hF1] at hi; exact hi.symm))
    · refine ⟨1, h.symm, fun i hi => ?_⟩; fin_cases i
      · exfalso; exact hσne v (by change F 0 v = u at hi; rw [hF0] at hi; exact hi.trans h)
      · rfl
  let W : Finset (List (Fin 2)) := insert [1] ((Finset.range (n - 1)).image (fun k => List.replicate k 0))
  have hend_rep : ∀ (k : ℕ) (v : Fin n),
      OMA.S_arxiv_2509_13432.endpoint F (List.replicate k 0) v = c' (e v + (k : ZMod p)) := by
    intro k v; induction k with
    | zero => simp [OMA.S_arxiv_2509_13432.endpoint, her]
    | succ k ih =>
      change F 0 (OMA.S_arxiv_2509_13432.endpoint F (List.replicate k 0) v) = _
      rw [ih, hF0, hσa, hel, Nat.cast_add, Nat.cast_one, add_assoc]
  have hp1 : ((n - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ← hpn, ZMod.natCast_self]
  have hneg1 : ((n - 1 : ℕ) : ZMod p) = -1 := eq_neg_of_add_eq_zero_left (by simpa using hp1)
  refine ⟨F, hF_edge, hF_uniq, W,
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩),
    fun i => by fin_cases i; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩); exact Finset.mem_insert_self [1] _,
    fun v u => ?_⟩
  let k := (e u - e v).val
  have hk_lt : k < n := hpn ▸ ZMod.val_lt (e u - e v)
  have hk_eq : e v + (k : ZMod p) = e u := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hW_ex : ∃ w ∈ W, OMA.S_arxiv_2509_13432.endpoint F w v = u := by
    by_cases hkn : k < n - 1
    · refine ⟨List.replicate k 0, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn, rfl⟩), ?_⟩
      rw [hend_rep, hk_eq, her]
    · have hk1 : k = n - 1 := by omega
      refine ⟨[1], Finset.mem_insert_self [1] _, ?_⟩
      change F 1 v = u; rw [hF1, hσi, sub_eq_add_neg, ← hneg1, ← hk1, hk_eq, her]
  obtain ⟨w0, hw0m, hw0e⟩ := hW_ex
  refine ⟨w0, ⟨hw0m, hw0e⟩, fun w ⟨hwm, hwe⟩ => ?_⟩
  have hof : ∀ x ∈ W, ∃ m < n, OMA.S_arxiv_2509_13432.endpoint F x v = c' (e v + (m : ZMod p)) ∧
      (x = [1] ∧ m = n - 1 ∨ m < n - 1 ∧ x = List.replicate m 0) := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxi
    · exact ⟨n - 1, by omega, by change F 1 v = _; rw [hF1, hσi, hneg1, sub_eq_add_neg], Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hxi
      have hmlt := Finset.mem_range.mp hm
      exact ⟨m, by omega, hend_rep m v, Or.inr ⟨hmlt, rfl⟩⟩
  obtain ⟨m1, hm1l, hm1e, hm1f⟩ := hof w hwm
  obtain ⟨m0, hm0l, hm0e, hm0f⟩ := hof w0 hw0m
  have hmeq : m1 = m0 := by
    have hz := add_left_cancel (hcinj ((hm1e.symm.trans hwe).trans (hw0e.symm.trans hm0e)))
    have h1 : ((m1 : ZMod p)).val = m1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hpn.symm ▸ hm1l)]
    have h0 : ((m0 : ZMod p)).val = m0 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hpn.symm ▸ hm0l)]
    rw [hz] at h1
    exact h1.symm.trans h0
  subst hmeq
  rcases hm1f with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rcases hm0f with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> first | rfl | omega
