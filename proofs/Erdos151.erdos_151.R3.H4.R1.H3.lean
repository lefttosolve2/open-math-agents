import OMAReductions.R_Erdos151_erdos_151_R3_H4_R1

/-!
# Exoo 46-Vertex Ramsey(3, 11) Lower Bound (Erdős 151)

Proves `OMA.R_Erdos151_erdos_151_R3_H4_R1.H3`: if `Erdos151.H m = 11`, then `47 ≤ m`.
We exhibit Geoffrey Exoo's 46-vertex triangle-free graph (`g.3.11.46`) on `Fin 46` and
verify by pure kernel reduction (`decide`) both triangle-freeness and a branch-and-bound
certificate covering every non-neighborhood leaf with disjoint `v1`, `e2`, and `c5` blocks
whose independence-number upper bound is `< 11`. Any `m ≤ 46` yields an induced triangle-free
subgraph on `Fin m` of `Erdos151.H m ≤ 10`, ruling out `Erdos151.H m = 11`.
-/

open SimpleGraph

def e151_pow2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | 14 => 16384
  | 15 => 32768
  | 16 => 65536
  | 17 => 131072
  | 18 => 262144
  | 19 => 524288
  | 20 => 1048576
  | 21 => 2097152
  | 22 => 4194304
  | 23 => 8388608
  | 24 => 16777216
  | 25 => 33554432
  | 26 => 67108864
  | 27 => 134217728
  | 28 => 268435456
  | 29 => 536870912
  | 30 => 1073741824
  | 31 => 2147483648
  | 32 => 4294967296
  | 33 => 8589934592
  | 34 => 17179869184
  | 35 => 34359738368
  | 36 => 68719476736
  | 37 => 137438953472
  | 38 => 274877906944
  | 39 => 549755813888
  | 40 => 1099511627776
  | 41 => 2199023255552
  | 42 => 4398046511104
  | 43 => 8796093022208
  | 44 => 17592186044416
  | 45 => 35184372088832
  | _ => 0

def e151_row : Nat → Nat
  | 0 => 2341092722982
  | 1 => 18702976712721
  | 2 => 18969798910081
  | 3 => 2766258843648
  | 4 => 2616778033282
  | 5 => 35547298996225
  | 6 => 2199333677440
  | 7 => 26461868116
  | 8 => 1925370351681
  | 9 => 215847432192
  | 10 => 64453476352
  | 11 => 23126255603793
  | 12 => 35184407251848
  | 13 => 38723388012
  | 14 => 35480798757376
  | 15 => 4591387152450
  | 16 => 29699703701536
  | 17 => 552775779840
  | 18 => 17741234831616
  | 19 => 4605278778370
  | 20 => 34084864668672
  | 21 => 8796764128316
  | 22 => 207233304714
  | 23 => 44256081217096
  | 24 => 65970731222920
  | 25 => 422735515712
  | 26 => 68761870353
  | 27 => 22027052253568
  | 28 => 44324197105737
  | 29 => 4436745650306
  | 30 => 35235949970196
  | 31 => 10999545858086
  | 32 => 71403955217
  | 33 => 4947836208770
  | 34 => 27488864486568
  | 35 => 11271739059200
  | 36 => 3852925927968
  | 37 => 1649306010129
  | 38 => 34670133556
  | 39 => 61787399651592
  | 40 => 35407711504646
  | 41 => 105227812953
  | 42 => 9279408128
  | 43 => 603739717632
  | 44 => 567088056326
  | 45 => 1650634805280
  | _ => 0

def e151_adj (u v : Nat) : Bool :=
  (e151_row u / e151_pow2 v) % 2 == 1

def e151_checkSymm : Bool :=
  (List.range 46).all fun u => (List.range 46).all fun v => e151_adj u v == e151_adj v u

def e151_checkIrrefl : Bool :=
  (List.range 46).all fun u => !e151_adj u u

def e151_checkTri : Bool :=
  (List.range 46).all fun u =>
    (List.range 46).all fun v =>
      !e151_adj u v || (List.range 46).all fun w => !(e151_adj u w && e151_adj v w)

lemma e151_checkSymm_ok : e151_checkSymm = true := by decide
lemma e151_checkIrrefl_ok : e151_checkIrrefl = true := by decide
lemma e151_checkTri_ok : e151_checkTri = true := by decide

lemma e151_adj_symm {u v : Fin 46} (h : e151_adj u.1 v.1 = true) :
    e151_adj v.1 u.1 = true := by
  have h1 := List.all_eq_true.mp e151_checkSymm_ok u.1 (List.mem_range.mpr u.2)
  have h2 := List.all_eq_true.mp h1 v.1 (List.mem_range.mpr v.2)
  rw [← beq_iff_eq.mp h2]
  exact h

lemma e151_adj_irrefl (u : Fin 46) : e151_adj u.1 u.1 = false := by
  have h1 := List.all_eq_true.mp e151_checkIrrefl_ok u.1 (List.mem_range.mpr u.2)
  simpa using h1

def e151_graph : SimpleGraph (Fin 46) where
  Adj u v := e151_adj u.1 v.1 = true
  symm := ⟨fun _ _ h => e151_adj_symm h⟩
  loopless := ⟨fun u h => by
    have hir := e151_adj_irrefl u
    rw [h] at hir
    cases hir⟩

lemma e151_graph_triFree : e151_graph.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hab' : e151_adj a.1 b.1 = true := hs.isClique (by simp) (by simp) hab
  have hac' : e151_adj a.1 c.1 = true := hs.isClique (by simp) (by simp) hac
  have hbc' : e151_adj b.1 c.1 = true := hs.isClique (by simp) (by simp) hbc
  have h1 := List.all_eq_true.mp e151_checkTri_ok a.1 (List.mem_range.mpr a.2)
  have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr b.2)
  rw [hab'] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 c.1 (List.mem_range.mpr c.2)
  rw [hac', hbc'] at h3
  simp at h3

inductive E151Block where
  | v1 (a : Nat)
  | e2 (a b : Nat)
  | c5 (a b c d e : Nat)

inductive E151Cert where
  | leaf (blocks : List E151Block)
  | branch (v : Nat) (tIn tOut : E151Cert)

def e151_blockMem (x : Nat) : E151Block → Bool
  | .v1 a => x == a
  | .e2 a b => x == a || x == b
  | .c5 a b c d e => x == a || x == b || x == c || x == d || x == e

def e151_blockValid : E151Block → Bool
  | .v1 a => Nat.ble (a + 1) 46
  | .e2 a b => Nat.ble (a + 1) 46 && Nat.ble (b + 1) 46 && e151_adj a b
  | .c5 a b c d e =>
      Nat.ble (a + 1) 46 && Nat.ble (b + 1) 46 && Nat.ble (c + 1) 46 &&
      Nat.ble (d + 1) 46 && Nat.ble (e + 1) 46 &&
      e151_adj a b && e151_adj b c && e151_adj c d && e151_adj d e && e151_adj e a

def e151_blockCap : E151Block → Nat
  | .v1 _ => 1
  | .e2 _ _ => 1
  | .c5 _ _ _ _ _ => 2

def e151_blocksMem (x : Nat) (blocks : List E151Block) : Bool :=
  blocks.any (e151_blockMem x)

def e151_capSum : List E151Block → Nat
  | [] => 0
  | b :: bs => e151_blockCap b + e151_capSum bs

def e151_checkCert : E151Cert → List Nat → Nat → Bool
  | .leaf blocks, rem, need =>
      blocks.all e151_blockValid &&
      rem.all (fun x => e151_blocksMem x blocks) &&
      Nat.ble (e151_capSum blocks + 1) need
  | .branch v tIn tOut, rem, need =>
      if need == 0 then false
      else
        Nat.ble (v + 1) 46 &&
        e151_checkCert tIn (rem.filter (fun x => x != v && !e151_adj v x)) (need - 1) &&
        e151_checkCert tOut (rem.filter (fun x => x != v)) need

lemma e151_lt_of_ble {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.le_of_ble_eq_true h

lemma e151_edge_card_le {s : Finset (Fin 46)} (hs : e151_graph.IsIndepSet (s : Set (Fin 46)))
    {a b : Nat} (ha : a < 46) (hb : b < 46) (hadj : e151_adj a b = true) :
    (s.filter (fun x : Fin 46 => x.1 == a || x.1 == b)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  by_contra hxy
  have hxv := (Finset.mem_filter.mp hx).1
  have hyv := (Finset.mem_filter.mp hy).1
  have hxab := (Finset.mem_filter.mp hx).2
  have hyab := (Finset.mem_filter.mp hy).2
  have hneq : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  simp only [Bool.or_eq_true, beq_iff_eq] at hxab hyab
  rcases hxab with hxa | hxa <;> rcases hyab with hye | hye
  · exact hneq (hxa.trans hye.symm)
  · have h1 : x = ⟨a, ha⟩ := Fin.ext hxa
    have h2 : y = ⟨b, hb⟩ := Fin.ext hye
    subst h1; subst h2
    exact hs hxv hyv hxy hadj
  · have h1 : x = ⟨b, hb⟩ := Fin.ext hxa
    have h2 : y = ⟨a, ha⟩ := Fin.ext hye
    subst h1; subst h2
    exact hs hxv hyv hxy (e151_adj_symm (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hadj)
  · exact hneq (hxa.trans hye.symm)

lemma e151_block_card_le {s : Finset (Fin 46)} (hs : e151_graph.IsIndepSet (s : Set (Fin 46)))
    {b : E151Block} (hb : e151_blockValid b = true) :
    (s.filter (fun x => e151_blockMem x.1 b = true)).card ≤ e151_blockCap b := by
  cases b with
  | v1 a =>
    dsimp only [e151_blockValid] at hb
    have ha : a < 46 := e151_lt_of_ble hb
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hxa := beq_iff_eq.mp (Finset.mem_filter.mp hx).2
    have hya := beq_iff_eq.mp (Finset.mem_filter.mp hy).2
    exact Fin.ext (hxa.trans hya.symm)
  | e2 a b =>
    dsimp only [e151_blockValid] at hb
    simp only [Bool.and_eq_true] at hb
    exact e151_edge_card_le hs (e151_lt_of_ble hb.1.1) (e151_lt_of_ble hb.1.2) hb.2
  | c5 a b c d e =>
    dsimp only [e151_blockValid] at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb'⟩, hc⟩, hd⟩, he⟩, hab⟩, hbc⟩, hcd⟩, hde⟩, hea⟩ := hb
    have ha' : a < 46 := e151_lt_of_ble ha
    have hb'' : b < 46 := e151_lt_of_ble hb'
    have hc' : c < 46 := e151_lt_of_ble hc
    have hd' : d < 46 := e151_lt_of_ble hd
    have he' : e < 46 := e151_lt_of_ble he
    let t := s.filter (fun x : Fin 46 => e151_blockMem x.1 (.c5 a b c d e) = true)
    change t.card ≤ 2
    by_cases hmem : (⟨e, he'⟩ : Fin 46) ∈ s
    · have hsub : t ⊆ insert ⟨e, he'⟩ (s.filter (fun x : Fin 46 => x.1 == b || x.1 == c)) := by
        intro x hx
        have hxs := (Finset.mem_filter.mp hx).1
        have hxm := (Finset.mem_filter.mp hx).2
        dsimp only [e151_blockMem] at hxm
        simp only [Bool.or_eq_true, beq_iff_eq] at hxm
        rcases hxm with (((hxa | hxb) | hxc) | hxd) | hxe
        · refine False.elim (hs hmem hxs ?_ ?_)
          · intro h
            have hne : e ≠ a := fun heq => by
              have hir := e151_adj_irrefl ⟨e, he'⟩
              rw [← heq] at hea
              rw [hea] at hir
              cases hir
            exact hne ((congrArg Fin.val h).trans hxa)
          · change e151_adj e x.1 = true
            rw [hxa]
            exact hea
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxs, by simp [hxb]⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxs, by simp [hxc]⟩)
        · refine False.elim (hs hxs hmem ?_ ?_)
          · intro h
            have hne : d ≠ e := fun heq => by
              have hir := e151_adj_irrefl ⟨e, he'⟩
              rw [heq] at hde
              rw [hde] at hir
              cases hir
            exact hne (hxd.symm.trans (congrArg Fin.val h))
          · change e151_adj x.1 e = true
            rw [hxd]
            exact hde
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hxe))
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hbc_card := e151_edge_card_le hs hb'' hc' hbc
      omega
    · have hsub : t ⊆ s.filter (fun x : Fin 46 => x.1 == a || x.1 == b) ∪
          s.filter (fun x : Fin 46 => x.1 == c || x.1 == d) := by
        intro x hx
        have hxs := (Finset.mem_filter.mp hx).1
        have hxm := (Finset.mem_filter.mp hx).2
        dsimp only [e151_blockMem] at hxm
        simp only [Bool.or_eq_true, beq_iff_eq] at hxm
        rcases hxm with (((hxa | hxb) | hxc) | hxd) | hxe
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxa]⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxb]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxc]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, by simp [hxd]⟩)
        · exact False.elim (hmem (by convert hxs using 1; exact Fin.ext hxe.symm))
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hab_card := e151_edge_card_le hs ha' hb'' hab
      have hcd_card := e151_edge_card_le hs hc' hd' hcd
      omega

lemma e151_blocks_card_le {s : Finset (Fin 46)} (hs : e151_graph.IsIndepSet (s : Set (Fin 46)))
    : ∀ (blocks : List E151Block), blocks.all e151_blockValid = true →
      ∀ (t : Finset (Fin 46)), t ⊆ s → (∀ x ∈ t, e151_blocksMem x.1 blocks = true) →
        t.card ≤ e151_capSum blocks
  | [], _, t, _, htmem => by
    have hempty : t = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have hm := htmem x hx
      simp [e151_blocksMem] at hm
    simp [hempty, e151_capSum]
  | b :: bs, hval, t, hsub, htmem => by
    simp only [List.all_cons, Bool.and_eq_true] at hval
    let tb := t.filter (fun x => e151_blockMem x.1 b = true)
    let tr := t.filter (fun x => e151_blockMem x.1 b = false)
    have hdisj : Disjoint tb tr := Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      rw [h1] at h2
      cases h2
    have hunion : t = tb ∪ tr := by
      ext x
      simp only [Finset.mem_union, tb, tr, Finset.mem_filter]
      cases hbm : e151_blockMem x.1 b <;> simp
    have htb_sub : tb ⊆ s.filter (fun x => e151_blockMem x.1 b = true) := fun x hx =>
      Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have htb_le : tb.card ≤ e151_blockCap b :=
      (Finset.card_le_card htb_sub).trans (e151_block_card_le hs hval.1)
    have htr_le : tr.card ≤ e151_capSum bs := by
      apply e151_blocks_card_le hs bs hval.2 tr (fun x hx => hsub (Finset.mem_filter.mp hx).1)
      intro x hx
      have hxt := (Finset.mem_filter.mp hx).1
      have hxnb := (Finset.mem_filter.mp hx).2
      have hm := htmem x hxt
      dsimp only [e151_blocksMem] at hm ⊢
      simp only [List.any_cons, Bool.or_eq_true] at hm
      rcases hm with hxb | hxbs
      · rw [hxb] at hxnb
        cases hxnb
      · exact hxbs
    have hcard : t.card = tb.card + tr.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    dsimp only [e151_capSum]
    omega

lemma e151_checkCert_sound :
    ∀ (c : E151Cert) (rem : List Nat) (need : Nat),
      e151_checkCert c rem need = true →
      ∀ (s : Finset (Fin 46)), e151_graph.IsIndepSet (s : Set (Fin 46)) →
        (∀ x ∈ s, x.1 ∈ rem) → need ≤ s.card → False
  | .leaf blocks, rem, need, hc, s, hs, hrem, hneed => by
    dsimp only [e151_checkCert] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hval, hall⟩, hcap⟩ := hc
    have hcap_lt : e151_capSum blocks < need := e151_lt_of_ble hcap
    have hle : s.card ≤ e151_capSum blocks := by
      apply e151_blocks_card_le hs blocks hval s (Finset.Subset.refl s)
      intro x hx
      exact List.all_eq_true.mp hall x.1 (hrem x hx)
    omega
  | .branch v tIn tOut, rem, need, hc, s, hs, hrem, hneed => by
    dsimp only [e151_checkCert] at hc
    by_cases hn0 : need = 0
    · simp [hn0] at hc
    have hne0 : (need == 0) = false := beq_false_of_ne hn0
    rw [if_neg (by simp [hne0])] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hv_ble, hcIn⟩, hcOut⟩ := hc
    have hv : v < 46 := e151_lt_of_ble hv_ble
    by_cases hvs : (⟨v, hv⟩ : Fin 46) ∈ s
    · let s' := s.erase ⟨v, hv⟩
      have hs' : e151_graph.IsIndepSet (s' : Set (Fin 46)) :=
        fun x hx y hy hxy => hs (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
      have hrem' : ∀ x ∈ s', x.1 ∈ rem.filter (fun u => u != v && !e151_adj v u) := by
        intro x hx
        have hxs := Finset.mem_of_mem_erase hx
        have hne : x ≠ ⟨v, hv⟩ := (Finset.mem_erase.mp hx).1
        have hne_val : x.1 ≠ v := fun h => hne (Fin.ext h)
        have hnadj : e151_adj v x.1 = false := by
          by_contra h
          have hadj : e151_adj v x.1 = true := Bool.eq_true_of_not_eq_false h
          exact hs hvs hxs hne.symm hadj
        exact List.mem_filter.mpr ⟨hrem x hxs, by simp [hne_val, hnadj]⟩
      have hcard' : need - 1 ≤ s'.card := by
        rw [Finset.card_erase_of_mem hvs]
        omega
      exact e151_checkCert_sound tIn _ (need - 1) hcIn s' hs' hrem' hcard'
    · have hrem' : ∀ x ∈ s, x.1 ∈ rem.filter (fun u => u != v) := by
        intro x hx
        have hne : x.1 ≠ v := fun h => hvs (by convert hx using 1; exact Fin.ext h.symm)
        exact List.mem_filter.mpr ⟨hrem x hx, bne_iff_ne.mpr hne⟩
      exact e151_checkCert_sound tOut _ need hcOut s hs hrem' hneed

def e151_cert_00 : E151Cert :=
  .branch 25
    (
      .branch 44
        (
          .leaf [.e2 0 8, .e2 3 13, .e2 4 7, .e2 10 17, .e2 14 45, .e2 15 42]
        )
        (
          .branch 0
            (
              .leaf [.e2 3 13, .e2 4 7, .e2 10 17, .e2 14 45, .e2 15 42, .v1 18]
            )
            (
              .leaf [.c5 1 4 11 42 15, .e2 3 13, .e2 2 7, .e2 8 18, .e2 10 17, .e2 14 45]
            )
        )
    )
    (
      .branch 8
        (
          .branch 1
            (
              .leaf [.e2 3 13, .e2 2 7, .e2 10 17, .e2 11 42, .e2 14 45, .v1 37]
            )
            (
              .leaf [.c5 2 7 4 11 44, .c5 10 17 29 42 33, .e2 3 13, .e2 14 45, .e2 15 37]
            )
        )
        (
          .branch 44
            (
              .branch 7
                (
                  .leaf [.e2 0 37, .e2 3 13, .e2 10 17, .e2 15 42, .e2 30 45, .e2 14 38]
                )
                (
                  .leaf [.c5 3 12 15 6 13, .c5 4 30 45 14 38, .c5 10 17 29 42 33, .e2 0 37]
                )
            )
            (
              .branch 7
                (
                  .leaf [.c5 0 1 15 42 11, .e2 3 13, .e2 10 17, .e2 18 37, .e2 30 45, .e2 14 38]
                )
                (
                  .branch 1
                    (
                      .leaf [.c5 2 30 45 14 38, .c5 3 12 11 6 13, .e2 10 17, .e2 18 37, .e2 27 42]
                    )
                    (
                      .branch 11
                        (
                          .leaf [.c5 2 30 45 14 38, .c5 10 17 29 18 33, .e2 3 13, .e2 15 37, .v1 27]
                        )
                        (
                          .branch 2
                            (
                              .leaf [.c5 10 17 29 18 33, .e2 3 12, .e2 4 37, .e2 6 15, .e2 14 45, .e2 27 42]
                            )
                            (
                              .leaf [.c5 3 12 15 6 13, .c5 4 30 45 14 38, .c5 10 17 29 18 33, .e2 0 37, .e2 27 42]
                            )
                        )
                    )
                )
            )
        )
    )

def e151_cert_01 : E151Cert :=
  .branch 29
    (
      .branch 24
        (
          .branch 11
            (
              .leaf [.c5 2 30 34 14 38, .e2 13 20, .e2 15 37, .e2 16 33, .v1 27]
            )
            (
              .branch 2
                (
                  .leaf [.e2 4 37, .e2 6 15, .e2 12 20, .e2 14 34, .e2 16 33, .v1 27]
                )
                (
                  .leaf [.c5 4 30 34 14 38, .c5 6 13 20 12 15, .e2 0 37, .e2 16 33, .e2 27 31]
                )
            )
        )
        (
          .branch 2
            (
              .leaf [.c5 3 12 20 10 34, .c5 4 11 6 15 37, .e2 8 27, .e2 14 45, .e2 16 33]
            )
            (
              .branch 12
                (
                  .leaf [.c5 4 30 34 14 38, .e2 0 37, .e2 6 13, .e2 10 33, .e2 16 44, .e2 27 31]
                )
                (
                  .branch 44
                    (
                      .leaf [.c5 0 8 6 15 37, .c5 4 30 45 14 38, .e2 3 13, .e2 10 33, .v1 31]
                    )
                    (
                      .branch 8
                        (
                          .leaf [.c5 3 13 20 10 34, .e2 14 45, .e2 15 37, .e2 4 11, .e2 16 33, .v1 31]
                        )
                        (
                          .leaf [.c5 0 11 6 15 37, .c5 3 13 20 10 34, .c5 4 30 45 14 38, .e2 16 33, .e2 27 31]
                        )
                    )
                )
            )
        )
    )
    (
      .branch 35
        (
          .branch 7
            (
              .branch 44
                (
                  .leaf [.c5 3 21 14 45 23, .e2 8 0, .e2 17 31, .e2 25 37, .v1 42]
                )
                (
                  .leaf [.c5 0 1 31 18 8, .c5 3 21 14 45 23, .e2 16 17, .e2 20 42, .e2 25 37]
                )
            )
            (
              .branch 44
                (
                  .branch 25
                    (
                      .leaf [.c5 3 21 14 45 23, .e2 0 8, .e2 17 31, .v1 4, .v1 42]
                    )
                    (
                      .leaf [.c5 3 12 8 6 23, .e2 0 37, .e2 4 21, .e2 14 45, .e2 17 31, .e2 33 42]
                    )
                )
                (
                  .branch 33
                    (
                      .branch 3
                        (
                          .leaf [.e2 4 37, .e2 6 8, .e2 0 2, .e2 14 45, .e2 17 31, .v1 20]
                        )
                        (
                          .branch 45
                            (
                              .leaf [.c5 0 2 21 4 37, .e2 6 8, .e2 17 31, .v1 20, .v1 34]
                            )
                            (
                              .leaf [.c5 0 2 21 4 37, .e2 14 34, .e2 17 31, .e2 20 12, .e2 23 6, .e2 8 24]
                            )
                        )
                    )
                    (
                      .branch 8
                        (
                          .leaf [.c5 1 4 21 2 31, .c5 3 23 45 14 34, .e2 16 17, .e2 20 42, .e2 25 37]
                        )
                        (
                          .branch 45
                            (
                              .branch 37
                                (
                                  .leaf [.e2 1 31, .e2 2 21, .e2 3 34, .e2 16 17, .e2 20 42, .v1 6]
                                )
                                (
                                  .leaf [.c5 0 1 4 21 2, .e2 3 34, .e2 6 25, .e2 16 17, .e2 18 31, .e2 20 42]
                                )
                            )
                            (
                              .branch 37
                                (
                                  .leaf [.c5 3 12 20 42 24, .e2 1 31, .e2 2 21, .e2 6 23, .e2 14 34, .e2 16 17]
                                )
                                (
                                  .branch 3
                                    (
                                      .leaf [.e2 4 1, .e2 0 2, .e2 6 25, .e2 16 17, .e2 18 31, .e2 20 42, .v1 14]
                                    )
                                    (
                                      .leaf [.c5 0 1 4 21 2, .c5 12 20 42 24 25, .e2 6 23, .e2 14 34, .e2 16 17, .e2 18 31]
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
        (
          .branch 25
            (
              .branch 2
                (
                  .leaf [.c5 1 4 11 42 15, .c5 3 23 45 14 34, .e2 8 18, .e2 16 17, .e2 10 20]
                )
                (
                  .branch 34
                    (
                      .leaf [.c5 0 1 31 18 8, .e2 13 20, .e2 16 17, .e2 21 4, .e2 11 42, .e2 23 45]
                    )
                    (
                      .branch 21
                        (
                          .branch 44
                            (
                              .leaf [.e2 0 8, .e2 15 42, .e2 17 31, .e2 23 45, .v1 7, .v1 13]
                            )
                            (
                              .branch 31
                                (
                                  .leaf [.e2 0 8, .e2 13 20, .e2 15 42, .e2 23 45, .v1 7, .v1 16]
                                )
                                (
                                  .leaf [.c5 0 1 15 42 11, .e2 8 18, .e2 13 20, .e2 16 17, .e2 23 45, .v1 7]
                                )
                            )
                        )
                        (
                          .branch 44
                            (
                              .leaf [.e2 0 8, .e2 4 7, .e2 13 3, .e2 14 45, .e2 15 42, .e2 23 10, .e2 17 31]
                            )
                            (
                              .branch 31
                                (
                                  .leaf [.c5 3 13 20 10 23, .e2 0 8, .e2 4 7, .e2 14 45, .e2 15 42, .v1 16]
                                )
                                (
                                  .leaf [.c5 0 1 15 42 11, .c5 3 13 20 10 23, .e2 4 7, .e2 8 18, .e2 14 45, .e2 16 17]
                                )
                            )
                        )
                    )
                )
            )
            (
              .branch 7
                (
                  .branch 23
                    (
                      .branch 37
                        (
                          .leaf [.c5 1 31 17 16 44, .e2 8 30, .e2 11 42, .e2 13 20, .e2 14 21]
                        )
                        (
                          .leaf [.c5 0 1 15 42 11, .c5 16 17 31 18 44, .e2 8 30, .e2 13 20, .e2 14 21]
                        )
                    )
                    (
                      .branch 37
                        (
                          .leaf [.c5 1 31 17 16 44, .c5 3 13 20 10 21, .c5 8 30 45 14 38, .e2 11 42]
                        )
                        (
                          .leaf [.c5 0 1 15 42 11, .c5 3 13 20 10 21, .c5 8 30 45 14 38, .c5 16 17 31 18 44]
                        )
                    )
                )
                (
                  .branch 8
                    (
                      .branch 44
                        (
                          .leaf [.c5 3 21 14 45 23, .e2 4 37, .e2 15 42, .e2 31 17, .e2 10 33, .v1 13]
                        )
                        (
                          .branch 1
                            (
                              .leaf [.c5 2 13 20 10 21, .c5 3 23 45 14 34, .e2 11 42, .e2 16 17, .v1 37]
                            )
                            (
                              .leaf [.c5 2 13 20 10 21, .c5 3 23 45 14 34, .c5 4 11 42 15 37, .e2 31 17, .e2 16 33]
                            )
                        )
                    )
                    (
                      .branch 44
                        (
                          .branch 10
                            (
                              .leaf [.c5 3 12 15 6 13, .c5 4 30 45 14 38, .e2 0 37, .v1 31, .v1 42]
                            )
                            (
                              .leaf [.c5 3 12 15 6 13, .c5 4 21 14 45 30, .e2 0 37, .e2 17 31, .e2 23 38, .e2 33 42]
                            )
                        )
                        (
                          .branch 2
                            (
                              .branch 42
                                (
                                  .leaf [.c5 3 12 45 14 34, .e2 1 4, .e2 6 23, .e2 10 17, .e2 18 37, .v1 16]
                                )
                                (
                                  .branch 15
                                    (
                                      .leaf [.e2 4 11, .e2 14 45, .e2 18 33, .e2 16 17, .e2 20 10, .e2 24 3, .e2 23 27]
                                    )
                                    (
                                      .branch 10
                                        (
                                          .leaf [.e2 1 4, .e2 3 12, .e2 6 11, .e2 14 45, .e2 18 37, .v1 16, .v1 27]
                                        )
                                        (
                                          .branch 45
                                            (
                                              .leaf [.c5 1 4 37 18 33, .e2 3 34, .e2 6 11, .e2 16 17, .v1 20, .v1 27]
                                            )
                                            (
                                              .branch 3
                                                (
                                                  .leaf [.c5 1 4 37 18 33, .e2 6 11, .e2 16 17, .v1 14, .v1 20, .v1 27]
                                                )
                                                (
                                                  .leaf [.c5 1 4 37 18 33, .e2 14 34, .e2 16 17, .e2 20 12, .e2 11 6, .e2 23 27, .v1 24]
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              .branch 42
                                (
                                  .branch 14
                                    (
                                      .leaf [.c5 0 1 31 18 37, .e2 4 30, .e2 12 3, .e2 13 6, .e2 16 17, .e2 10 23]
                                    )
                                    (
                                      .leaf [.c5 0 1 31 18 37, .c5 3 12 45 30 34, .c5 4 21 10 23 38, .e2 6 13, .e2 16 17]
                                    )
                                )
                                (
                                  .branch 10
                                    (
                                      .branch 11
                                        (
                                          .leaf [.e2 1 15, .e2 3 13, .e2 18 37, .e2 30 45, .e2 14 38, .v1 16, .v1 27]
                                        )
                                        (
                                          .leaf [.c5 0 1 31 18 37, .c5 3 12 15 6 13, .c5 4 30 45 14 38, .v1 16, .v1 27]
                                        )
                                    )
                                    (
                                      .branch 1
                                        (
                                          .branch 3
                                            (
                                              .leaf [.e2 6 11, .e2 16 17, .e2 18 37, .e2 30 45, .e2 14 38, .v1 20, .v1 27]
                                            )
                                            (
                                              .leaf [.c5 6 11 12 20 13, .c5 14 21 27 23 38, .e2 16 17, .e2 18 37, .e2 24 45, .e2 30 34]
                                            )
                                        )
                                        (
                                          .branch 3
                                            (
                                              .leaf [.c5 0 11 6 15 37, .c5 4 30 45 14 38, .c5 16 17 31 18 33, .v1 20, .v1 27]
                                            )
                                            (
                                              .branch 11
                                                (
                                                  .leaf [.c5 14 21 27 23 38, .e2 13 20, .e2 17 16, .e2 24 45, .e2 30 34, .e2 15 37, .e2 18 33]
                                                )
                                                (
                                                  .branch 14
                                                    (
                                                      .leaf [.c5 6 13 20 12 15, .c5 16 17 31 18 33, .e2 0 37, .e2 4 30, .e2 23 27, .v1 24]
                                                    )
                                                    (
                                                      .leaf [.c5 4 21 27 23 38, .c5 6 13 20 12 15, .c5 16 17 31 18 33, .e2 0 37, .e2 24 45, .e2 30 34]
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )

def e151_cert_10 : E151Cert :=
  .branch 38
    (
      .branch 12
        (
          .branch 32
            (
              .leaf [.e2 6 41, .e2 17 26, .e2 21 43, .e2 30 22, .e2 33 42, .e2 37 40]
            )
            (
              .branch 17
                (
                  .leaf [.e2 13 6, .e2 21 43, .e2 30 22, .e2 33 42, .e2 40 37, .e2 0 41]
                )
                (
                  .leaf [.c5 0 26 13 6 41, .c5 10 21 29 42 33, .e2 30 22, .e2 31 43, .e2 37 40]
                )
            )
        )
        (
          .branch 32
            (
              .branch 37
                (
                  .leaf [.e2 17 26, .e2 30 45, .e2 42 33, .e2 7 6, .e2 41 3, .e2 21 43]
                )
                (
                  .leaf [.c5 3 22 7 6 41, .c5 9 30 19 42 33, .e2 17 26, .e2 21 43, .e2 40 45]
                )
            )
            (
              .branch 19
                (
                  .branch 21
                    (
                      .leaf [.c5 0 26 15 6 41, .e2 22 7, .e2 31 17, .e2 9 33, .e2 40 45]
                    )
                    (
                      .leaf [.c5 0 26 15 6 41, .c5 7 29 17 9 33, .e2 3 22, .e2 31 43, .e2 40 45]
                    )
                )
                (
                  .branch 33
                    (
                      .leaf [.c5 0 26 13 3 41, .c5 17 29 21 43 31, .c5 22 30 45 40 37, .e2 6 15]
                    )
                    (
                      .branch 37
                        (
                          .leaf [.c5 3 21 43 31 41, .e2 10 17, .e2 26 13, .e2 6 7, .e2 29 42, .e2 30 45]
                        )
                        (
                          .branch 17
                            (
                              .leaf [.c5 3 13 6 7 22, .e2 0 41, .e2 15 42, .e2 21 43, .e2 30 45, .v1 40]
                            )
                            (
                              .branch 21
                                (
                                  .leaf [.c5 0 26 13 6 41, .e2 7 22, .e2 9 30, .e2 15 42, .e2 40 45, .v1 31]
                                )
                                (
                                  .branch 13
                                    (
                                      .leaf [.e2 0 41, .e2 15 42, .e2 29 7, .e2 22 30, .e2 31 43, .e2 40 45, .v1 10]
                                    )
                                    (
                                      .branch 41
                                        (
                                          .leaf [.e2 9 30, .e2 22 7, .e2 26 15, .e2 29 42, .e2 40 45, .v1 10, .v1 43]
                                        )
                                        (
                                          .leaf [.c5 6 7 29 42 15, .e2 0 26, .e2 3 22, .e2 9 30, .e2 31 43, .e2 40 45, .v1 10]
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )
    (
      .branch 30
        (
          .branch 6
            (
              .branch 32
                (
                  .leaf [.e2 5 21, .e2 3 12, .e2 17 26, .e2 33 42, .e2 37 40, .v1 43]
                )
                (
                  .leaf [.c5 0 5 21 14 26, .c5 10 17 29 42 33, .e2 3 12, .e2 31 43, .e2 37 40]
                )
            )
            (
              .branch 32
                (
                  .branch 3
                    (
                      .leaf [.e2 7 33, .e2 17 26, .e2 37 40, .v1 5, .v1 42, .v1 43]
                    )
                    (
                      .leaf [.c5 17 26 23 43 28, .e2 5 21, .e2 12 7, .e2 33 42, .e2 37 40, .v1 41]
                    )
                )
                (
                  .branch 29
                    (
                      .branch 41
                        (
                          .leaf [.e2 5 13, .e2 10 33, .e2 12 15, .e2 14 26, .e2 28 43, .e2 37 40]
                        )
                        (
                          .leaf [.c5 0 5 13 3 28, .e2 10 33, .e2 12 15, .e2 14 26, .e2 31 43, .e2 37 40]
                        )
                    )
                    (
                      .branch 43
                        (
                          .leaf [.c5 0 5 13 3 41, .c5 7 12 15 42 33, .e2 10 17, .e2 14 26, .e2 37 40]
                        )
                        (
                          .branch 17
                            (
                              .leaf [.c5 0 5 13 3 41, .c5 7 12 15 42 33, .e2 14 21, .e2 37 40, .v1 23]
                            )
                            (
                              .leaf [.c5 0 5 13 3 28, .c5 7 12 15 42 33, .c5 10 21 14 26 23, .e2 31 41, .e2 37 40]
                            )
                        )
                    )
                )
            )
        )
        (
          .branch 32
            (
              .branch 12
                (
                  .branch 43
                    (
                      .leaf [.e2 6 41, .e2 17 26, .e2 22 37, .e2 33 42, .v1 5, .v1 40]
                    )
                    (
                      .leaf [.c5 6 23 26 17 28, .e2 5 21, .e2 22 37, .e2 33 42, .e2 35 41, .v1 40]
                    )
                )
                (
                  .branch 23
                    (
                      .leaf [.c5 7 22 37 25 33, .e2 5 21, .e2 8 40, .e2 17 28, .e2 19 42, .e2 35 41]
                    )
                    (
                      .branch 28
                        (
                          .leaf [.c5 7 22 37 9 33, .e2 5 21, .e2 8 40, .e2 19 42, .e2 25 26, .e2 35 41]
                        )
                        (
                          .branch 37
                            (
                              .leaf [.c5 3 21 43 35 41, .e2 5 45, .e2 8 6, .e2 7 33, .e2 17 26, .v1 42]
                            )
                            (
                              .branch 6
                                (
                                  .leaf [.e2 19 42, .e2 22 3, .e2 26 17, .e2 9 33, .e2 35 43, .e2 21 5, .e2 40 45]
                                )
                                (
                                  .leaf [.c5 3 21 43 35 41, .c5 9 17 26 25 33, .e2 5 45, .e2 7 22, .e2 8 40, .e2 19 42]
                                )
                            )
                        )
                    )
                )
            )
            (
              .branch 13
                (
                  .branch 37
                    (
                      .branch 23
                        (
                          .leaf [.e2 8 12, .e2 7 33, .e2 14 21, .e2 28 17, .e2 31 41, .v1 42]
                        )
                        (
                          .leaf [.c5 7 29 17 10 33, .c5 14 21 43 28 45, .e2 8 12, .e2 31 41, .v1 42]
                        )
                    )
                    (
                      .branch 12
                        (
                          .branch 21
                            (
                              .leaf [.c5 0 28 17 31 41, .e2 33 42, .v1 22, .v1 23, .v1 40]
                            )
                            (
                              .branch 17
                                (
                                  .leaf [.e2 0 41, .e2 14 22, .e2 23 43, .e2 33 42, .v1 4, .v1 40]
                                )
                                (
                                  .leaf [.c5 0 28 43 31 41, .c5 10 23 29 42 33, .e2 14 22, .v1 4, .v1 40]
                                )
                            )
                        )
                        (
                          .branch 29
                            (
                              .leaf [.c5 0 8 40 45 28, .e2 4 41, .e2 10 33, .e2 14 22, .e2 31 43, .v1 15]
                            )
                            (
                              .branch 28
                                (
                                  .leaf [.c5 4 7 22 14 21, .e2 8 40, .e2 15 42, .e2 23 10, .e2 25 33, .e2 31 41]
                                )
                                (
                                  .branch 21
                                    (
                                      .leaf [.e2 15 42, .e2 17 31, .e2 22 7, .e2 23 45, .e2 25 33, .e2 40 8, .e2 0 41]
                                    )
                                    (
                                      .branch 45
                                        (
                                          .leaf [.e2 8 0, .e2 15 42, .e2 22 7, .e2 4 41, .e2 25 33, .e2 10 17, .e2 31 43]
                                        )
                                        (
                                          .leaf [.c5 10 17 31 43 23, .e2 14 22, .e2 15 42, .e2 25 33, .e2 7 4, .e2 40 8, .e2 0 41]
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
                (
                  .branch 12
                    (
                      .branch 29
                        (
                          .leaf [.c5 0 5 31 43 28, .c5 4 26 14 22 37, .e2 6 41, .e2 10 33, .v1 40]
                        )
                        (
                          .branch 26
                            (
                              .leaf [.c5 6 28 43 31 41, .e2 5 21, .e2 22 37, .e2 35 10, .e2 33 42, .v1 40]
                            )
                            (
                              .branch 43
                                (
                                  .leaf [.e2 5 0, .e2 6 41, .e2 4 37, .e2 14 22, .e2 17 10, .e2 33 42, .v1 40]
                                )
                                (
                                  .branch 21
                                    (
                                      .leaf [.c5 0 28 17 31 41, .e2 6 23, .e2 22 37, .e2 33 42, .v1 35, .v1 40]
                                    )
                                    (
                                      .leaf [.c5 0 5 31 17 28, .c5 6 23 10 35 41, .e2 4 37, .e2 14 22, .e2 33 42, .v1 40]
                                    )
                                )
                            )
                        )
                    )
                    (
                      .branch 29
                        (
                          .branch 37
                            (
                              .leaf [.c5 3 28 43 31 41, .e2 5 45, .e2 6 8, .e2 10 33, .e2 14 26]
                            )
                            (
                              .branch 45
                                (
                                  .leaf [.c5 0 8 6 15 26, .e2 4 41, .e2 3 22, .e2 9 33, .e2 10 19, .e2 31 43]
                                )
                                (
                                  .leaf [.c5 0 5 31 43 28, .c5 4 26 15 6 41, .c5 9 14 19 10 33, .e2 3 22, .e2 8 40]
                                )
                            )
                        )
                        (
                          .branch 37
                            (
                              .branch 23
                                (
                                  .leaf [.e2 7 33, .e2 14 21, .e2 5 31, .e2 17 28, .e2 35 41, .v1 8, .v1 42]
                                )
                                (
                                  .branch 43
                                    (
                                      .leaf [.e2 3 41, .e2 5 45, .e2 8 6, .e2 7 33, .e2 10 17, .e2 14 26, .v1 42]
                                    )
                                    (
                                      .leaf [.c5 3 21 5 31 41, .c5 14 26 17 28 45, .e2 8 6, .e2 7 33, .e2 10 35, .v1 42]
                                    )
                                )
                            )
                            (
                              .branch 6
                                (
                                  .branch 14
                                    (
                                      .leaf [.c5 10 17 31 43 35, .e2 0 5, .e2 33 42, .v1 3, .v1 4, .v1 40]
                                    )
                                    (
                                      .leaf [.c5 0 5 21 4 26, .c5 10 17 31 43 35, .e2 3 22, .e2 9 33, .e2 19 42, .e2 40 45]
                                    )
                                )
                                (
                                  .branch 21
                                    (
                                      .branch 17
                                        (
                                          .leaf [.e2 19 42, .e2 15 35, .e2 22 7, .e2 23 45, .e2 25 33, .e2 40 8, .e2 0 41]
                                        )
                                        (
                                          .leaf [.c5 0 8 40 45 28, .c5 9 23 26 25 33, .e2 7 22, .e2 19 42, .e2 15 35, .e2 31 41]
                                        )
                                    )
                                    (
                                      .branch 26
                                        (
                                          .leaf [.c5 3 28 43 31 41, .e2 5 45, .e2 8 40, .e2 9 33, .e2 7 22, .e2 35 10, .e2 19 42]
                                        )
                                        (
                                          .branch 45
                                            (
                                              .branch 35
                                                (
                                                  .leaf [.e2 0 8, .e2 3 22, .e2 4 7, .e2 19 42, .e2 25 33, .e2 9 17, .v1 31]
                                                )
                                                (
                                                  .leaf [.c5 3 22 7 4 41, .e2 0 8, .e2 15 42, .e2 19 10, .e2 25 33, .e2 9 17, .e2 31 43]
                                                )
                                            )
                                            (
                                              .branch 10
                                                (
                                                  .leaf [.c5 0 5 31 43 28, .c5 3 22 7 4 41, .e2 8 40, .e2 9 14, .e2 15 42, .v1 25]
                                                )
                                                (
                                                  .branch 9
                                                    (
                                                      .leaf [.c5 0 5 31 43 28, .c5 3 22 7 4 41, .e2 8 40, .e2 19 42, .e2 15 35, .v1 25]
                                                    )
                                                    (
                                                      .branch 35
                                                        (
                                                          .leaf [.c5 0 5 31 17 28, .e2 4 7, .e2 8 40, .e2 23 3, .e2 22 14, .e2 19 42, .e2 25 33]
                                                        )
                                                        (
                                                          .leaf [.c5 0 5 31 17 28, .c5 3 22 7 4 41, .e2 8 40, .e2 14 19, .e2 15 42, .e2 23 43, .e2 25 33]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )

def e151_cert_11 : E151Cert :=
  .branch 31
    (
      .branch 37
        (
          .branch 23
            (
              .branch 7
                (
                  .leaf [.e2 8 30, .e2 14 21, .e2 35 13, .e2 20 42, .v1 16, .v1 28]
                )
                (
                  .leaf [.c5 8 12 20 42 24, .e2 13 35, .e2 16 33, .e2 21 14, .e2 30 34, .v1 28]
                )
            )
            (
              .branch 24
                (
                  .leaf [.c5 6 13 35 38 28, .e2 12 20, .e2 16 33, .e2 26 14, .e2 21 29, .e2 30 34]
                )
                (
                  .branch 14
                    (
                      .leaf [.c5 3 12 7 6 13, .c5 10 20 42 29 35, .e2 8 30, .e2 16 33, .v1 28]
                    )
                    (
                      .branch 12
                        (
                          .leaf [.c5 6 13 35 38 28, .c5 10 21 29 42 33, .e2 30 34, .v1 16, .v1 26]
                        )
                        (
                          .branch 35
                            (
                              .branch 28
                                (
                                  .leaf [.e2 16 33, .e2 7 34, .e2 20 42, .v1 8, .v1 21, .v1 26]
                                )
                                (
                                  .leaf [.e2 8 6, .e2 16 33, .e2 7 34, .e2 3 21, .e2 20 42, .v1 26, .v1 45]
                                )
                            )
                            (
                              .leaf [.c5 3 13 6 7 34, .c5 8 30 45 28 38, .c5 10 20 42 29 21, .e2 16 33, .v1 26]
                            )
                        )
                    )
                )
            )
        )
        (
          .branch 30
            (
              .branch 3
                (
                  .leaf [.c5 6 7 29 42 15, .c5 10 20 40 16 33, .e2 0 26, .e2 14 38]
                )
                (
                  .branch 42
                    (
                      .leaf [.c5 0 26 13 6 28, .c5 10 21 14 38 23, .e2 7 12, .e2 16 40, .v1 39]
                    )
                    (
                      .branch 23
                        (
                          .leaf [.e2 0 28, .e2 13 20, .e2 14 21, .e2 15 12, .e2 24 7, .e2 39 33, .e2 16 40]
                        )
                        (
                          .branch 20
                            (
                              .leaf [.c5 0 26 14 38 28, .e2 15 6, .e2 16 33, .e2 21 29, .e2 7 24, .v1 39]
                            )
                            (
                              .leaf [.c5 0 26 13 6 28, .c5 7 24 10 21 29, .e2 12 15, .e2 14 38, .e2 39 33, .e2 16 40]
                            )
                        )
                    )
                )
            )
            (
              .branch 12
                (
                  .branch 10
                    (
                      .leaf [.c5 0 26 4 38 28, .e2 6 13, .e2 14 22, .e2 16 40, .e2 29 42, .v1 39]
                    )
                    (
                      .branch 38
                        (
                          .leaf [.e2 0 26, .e2 6 13, .e2 21 29, .e2 22 16, .e2 24 42, .e2 33 39, .e2 34 40]
                        )
                        (
                          .branch 26
                            (
                              .leaf [.e2 6 28, .e2 21 29, .e2 22 16, .e2 24 42, .e2 33 39, .e2 34 40, .v1 35]
                            )
                            (
                              .leaf [.c5 6 13 35 29 23, .c5 14 22 16 40 34, .e2 0 28, .e2 4 21, .e2 24 42, .e2 33 39]
                            )
                        )
                    )
                )
                (
                  .branch 24
                    (
                      .branch 38
                        (
                          .leaf [.c5 13 19 16 22 20, .e2 0 26, .e2 6 15, .e2 21 29, .e2 33 39, .e2 34 40]
                        )
                        (
                          .branch 26
                            (
                              .leaf [.e2 6 28, .e2 19 16, .e2 21 29, .e2 22 20, .e2 33 39, .e2 34 40, .v1 35]
                            )
                            (
                              .branch 13
                                (
                                  .leaf [.c5 14 22 16 40 34, .e2 0 28, .e2 4 21, .e2 23 29, .e2 33 39, .v1 15]
                                )
                                (
                                  .leaf [.c5 6 15 35 29 23, .c5 14 19 16 40 34, .e2 0 28, .e2 4 21, .e2 20 22, .e2 33 39]
                                )
                            )
                        )
                    )
                    (
                      .branch 23
                        (
                          .branch 22
                            (
                              .leaf [.c5 13 19 42 15 35, .e2 4 21, .e2 25 33, .e2 28 0, .e2 34 40, .e2 8 39]
                            )
                            (
                              .branch 19
                                (
                                  .leaf [.e2 20 40, .e2 21 4, .e2 25 33, .e2 7 34, .e2 15 35, .e2 28 0, .e2 8 39]
                                )
                                (
                                  .leaf [.c5 4 7 34 14 21, .c5 8 39 33 16 40, .c5 13 20 42 15 35, .e2 0 28, .v1 25]
                                )
                            )
                        )
                        (
                          .branch 14
                            (
                              .branch 7
                                (
                                  .leaf [.c5 0 8 39 3 28, .c5 10 20 42 15 35, .e2 16 40, .v1 13, .v1 25]
                                )
                                (
                                  .leaf [.c5 0 8 39 3 28, .c5 6 13 20 42 15, .c5 10 33 25 29 35, .e2 16 40, .v1 4]
                                )
                            )
                            (
                              .branch 33
                                (
                                  .branch 26
                                    (
                                      .leaf [.c5 3 22 20 40 34, .e2 21 29, .e2 35 38, .e2 8 6, .e2 28 45, .v1 19]
                                    )
                                    (
                                      .leaf [.c5 0 8 40 45 28, .c5 3 13 6 15 34, .c5 4 21 29 35 38, .e2 20 22, .v1 19]
                                    )
                                )
                                (
                                  .branch 13
                                    (
                                      .leaf [.c5 0 8 39 45 28, .c5 4 7 29 25 38, .e2 21 10, .e2 22 16, .e2 40 34, .e2 15 42]
                                    )
                                    (
                                      .branch 34
                                        (
                                          .branch 28
                                            (
                                              .leaf [.c5 4 21 29 25 26, .c5 16 19 42 20 22, .e2 8 39, .v1 9, .v1 35]
                                            )
                                            (
                                              .leaf [.c5 0 8 6 25 26, .c5 4 21 29 35 38, .c5 16 19 42 20 22, .e2 39 45, .v1 9]
                                            )
                                        )
                                        (
                                          .branch 42
                                            (
                                              .branch 38
                                                (
                                                  .leaf [.e2 0 26, .e2 6 7, .e2 10 21, .e2 3 22, .e2 16 40, .e2 39 45, .v1 9]
                                                )
                                                (
                                                  .branch 28
                                                    (
                                                      .leaf [.e2 25 26, .e2 35 10, .e2 21 4, .e2 7 22, .e2 16 40, .e2 8 39, .v1 9]
                                                    )
                                                    (
                                                      .leaf [.c5 0 8 6 25 26, .c5 3 21 4 7 22, .e2 10 35, .e2 16 40, .e2 39 45, .v1 9]
                                                    )
                                                )
                                            )
                                            (
                                              .branch 28
                                                (
                                                  .branch 22
                                                    (
                                                      .leaf [.c5 4 21 29 25 26, .e2 15 35, .e2 10 19, .e2 39 8, .v1 9, .v1 40]
                                                    )
                                                    (
                                                      .leaf [.c5 4 7 29 25 26, .c5 10 19 16 40 20, .e2 8 39, .e2 15 35, .v1 9, .v1 21]
                                                    )
                                                )
                                                (
                                                  .branch 8
                                                    (
                                                      .leaf [.c5 3 21 4 7 22, .c5 15 26 25 29 35, .e2 16 19, .e2 10 20, .v1 9, .v1 45]
                                                    )
                                                    (
                                                      .branch 29
                                                        (
                                                          .leaf [.c5 10 19 16 22 20, .e2 0 26, .e2 3 39, .e2 4 38, .e2 6 15, .e2 40 45, .v1 9]
                                                        )
                                                        (
                                                          .leaf [.c5 3 21 4 7 22, .c5 6 15 35 38 25, .c5 10 19 16 40 20, .e2 0 26, .e2 39 45, .v1 9]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )
    (
      .branch 30
        (
          .branch 0
            (
              .branch 23
                (
                  .leaf [.c5 7 12 15 42 24, .e2 13 20, .e2 14 21, .e2 18 33, .e2 39 17, .e2 16 40]
                )
                (
                  .branch 33
                    (
                      .leaf [.c5 3 12 15 6 13, .e2 17 29, .e2 24 43, .e2 20 40, .e2 27 21, .e2 14 38]
                    )
                    (
                      .branch 24
                        (
                          .leaf [.c5 6 13 20 12 15, .e2 18 29, .e2 27 21, .e2 14 38, .e2 39 17, .e2 16 40]
                        )
                        (
                          .branch 21
                            (
                              .leaf [.c5 6 7 12 20 13, .e2 15 42, .e2 39 17, .e2 16 40, .v1 18, .v1 38]
                            )
                            (
                              .branch 12
                                (
                                  .leaf [.e2 6 13, .e2 10 17, .e2 14 38, .e2 18 29, .e2 27 42, .e2 39 43, .e2 16 40]
                                )
                                (
                                  .leaf [.c5 3 13 20 43 39, .c5 6 7 27 42 15, .e2 10 17, .e2 14 38, .e2 16 40, .e2 18 29]
                                )
                            )
                        )
                    )
                )
            )
            (
              .branch 16
                (
                  .branch 23
                    (
                      .leaf [.c5 7 12 11 42 24, .e2 1 15, .e2 13 20, .e2 14 21, .e2 28 18, .e2 37 39]
                    )
                    (
                      .branch 12
                        (
                          .leaf [.c5 6 13 26 18 28, .c5 10 21 27 42 24, .e2 1 29, .e2 14 38, .e2 37 39]
                        )
                        (
                          .branch 29
                            (
                              .leaf [.c5 3 13 20 10 24, .e2 11 6, .e2 27 28, .e2 38 14, .e2 26 15, .e2 37 39]
                            )
                            (
                              .branch 6
                                (
                                  .leaf [.c5 3 21 27 42 24, .e2 10 20, .e2 38 14, .e2 26 18, .e2 37 39, .v1 1]
                                )
                                (
                                  .branch 27
                                    (
                                      .leaf [.c5 3 13 20 10 24, .e2 1 15, .e2 38 14, .e2 26 18, .e2 37 39, .v1 11]
                                    )
                                    (
                                      .leaf [.c5 3 13 20 10 21, .c5 14 26 18 28 38, .e2 1 15, .e2 7 24, .e2 11 42, .e2 37 39]
                                    )
                                )
                            )
                        )
                    )
                )
                (
                  .branch 23
                    (
                      .branch 42
                        (
                          .leaf [.c5 5 13 32 14 21, .c5 17 28 18 37 39, .e2 1 40, .e2 7 12, .v1 41]
                        )
                        (
                          .branch 33
                            (
                              .leaf [.c5 5 13 32 14 21, .c5 11 12 15 37 40, .e2 17 28, .e2 20 41, .v1 24]
                            )
                            (
                              .leaf [.c5 1 15 12 11 40, .c5 5 13 32 14 21, .c5 17 28 18 37 39, .e2 7 24, .e2 20 41]
                            )
                        )
                    )
                    (
                      .branch 13
                        (
                          .branch 33
                            (
                              .leaf [.c5 11 12 15 37 40, .c5 14 21 27 28 38, .e2 17 29, .e2 24 43, .v1 41]
                            )
                            (
                              .branch 29
                                (
                                  .leaf [.c5 11 12 15 37 40, .e2 10 24, .e2 14 38, .e2 27 28, .e2 39 43, .v1 41]
                                )
                                (
                                  .branch 43
                                    (
                                      .branch 15
                                        (
                                          .leaf [.e2 7 27, .e2 10 17, .e2 11 40, .e2 14 38, .v1 18, .v1 41]
                                        )
                                        (
                                          .leaf [.c5 7 12 11 42 27, .e2 1 40, .e2 10 17, .e2 14 38, .e2 18 37, .v1 41]
                                        )
                                    )
                                    (
                                      .branch 42
                                        (
                                          .leaf [.c5 17 28 18 37 39, .e2 1 40, .e2 7 12, .e2 10 21, .e2 14 38, .v1 41]
                                        )
                                        (
                                          .leaf [.c5 1 15 12 11 40, .c5 7 24 10 21 27, .c5 17 28 18 37 39, .e2 14 38, .v1 41]
                                        )
                                    )
                                )
                            )
                        )
                        (
                          .branch 21
                            (
                              .branch 33
                                (
                                  .leaf [.c5 6 11 12 20 41, .e2 32 15, .e2 26 17, .e2 28 38, .e2 37 40, .v1 24]
                                )
                                (
                                  .branch 15
                                    (
                                      .leaf [.e2 7 24, .e2 11 40, .e2 18 28, .e2 17 39, .e2 20 41, .v1 38]
                                    )
                                    (
                                      .branch 11
                                        (
                                          .leaf [.c5 17 26 18 37 39, .e2 7 24, .e2 20 41, .e2 28 38, .v1 1, .v1 32]
                                        )
                                        (
                                          .leaf [.c5 6 7 12 20 41, .c5 17 26 18 37 39, .e2 1 40, .e2 24 42, .e2 28 38, .v1 32]
                                        )
                                    )
                                )
                            )
                            (
                              .branch 28
                                (
                                  .branch 15
                                    (
                                      .leaf [.e2 11 40, .e2 29 7, .e2 24 10, .e2 20 41, .e2 33 39, .v1 5, .v1 14]
                                    )
                                    (
                                      .branch 42
                                        (
                                          .leaf [.e2 1 40, .e2 7 12, .e2 10 32, .e2 14 26, .e2 37 39, .v1 5, .v1 41]
                                        )
                                        (
                                          .branch 40
                                            (
                                              .leaf [.c5 7 24 10 32 29, .e2 14 26, .e2 33 39, .v1 5, .v1 12, .v1 41]
                                            )
                                            (
                                              .leaf [.c5 1 29 32 10 33, .e2 11 12, .e2 7 24, .e2 14 26, .e2 20 41, .e2 37 39, .v1 5]
                                            )
                                        )
                                    )
                                )
                                (
                                  .branch 7
                                    (
                                      .leaf [.c5 1 15 42 11 40, .c5 3 39 43 20 41, .c5 10 17 26 14 32, .e2 5 38, .e2 18 37]
                                    )
                                    (
                                      .branch 42
                                        (
                                          .leaf [.c5 10 17 26 14 32, .e2 1 40, .e2 5 38, .e2 6 41, .e2 12 3, .e2 18 37, .e2 39 43]
                                        )
                                        (
                                          .branch 40
                                            (
                                              .branch 17
                                                (
                                                  .leaf [.c5 3 12 15 6 41, .e2 5 38, .e2 14 32, .e2 18 33, .e2 24 43, .v1 27]
                                                )
                                                (
                                                  .leaf [.c5 3 12 15 6 41, .c5 10 24 43 39 33, .c5 14 26 18 29 32, .e2 5 38, .v1 27]
                                                )
                                            )
                                            (
                                              .branch 39
                                                (
                                                  .leaf [.c5 1 15 26 18 29, .c5 6 11 12 20 41, .e2 5 38, .e2 14 32, .e2 10 24, .v1 27]
                                                )
                                                (
                                                  .branch 20
                                                    (
                                                      .branch 15
                                                        (
                                                          .leaf [.e2 3 24, .e2 5 38, .e2 17 29, .e2 18 33, .v1 11, .v1 14, .v1 27]
                                                        )
                                                        (
                                                          .leaf [.c5 14 26 17 29 32, .e2 1 33, .e2 3 24, .e2 5 38, .e2 6 11, .e2 18 37, .v1 27]
                                                        )
                                                    )
                                                    (
                                                      .branch 15
                                                        (
                                                          .leaf [.c5 10 17 29 18 33, .e2 5 38, .e2 41 3, .e2 24 43, .v1 11, .v1 14, .v1 27]
                                                        )
                                                        (
                                                          .branch 29
                                                            (
                                                              .leaf [.c5 3 12 11 6 41, .e2 5 38, .e2 14 26, .e2 33 10, .e2 24 43, .v1 27, .v1 37]
                                                            )
                                                            (
                                                              .leaf [.c5 3 12 11 6 41, .c5 10 17 26 14 32, .e2 1 33, .e2 5 38, .e2 18 37, .e2 24 43, .v1 27]
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
        (
          .branch 12
            (
              .branch 0
                (
                  .branch 43
                    (
                      .leaf [.c5 10 17 29 18 33, .e2 4 38, .e2 6 13, .e2 14 22, .e2 27 42, .v1 40]
                    )
                    (
                      .branch 10
                        (
                          .leaf [.e2 4 38, .e2 6 13, .e2 14 22, .e2 16 40, .e2 18 29, .e2 27 42, .v1 39]
                        )
                        (
                          .branch 35
                            (
                              .leaf [.c5 14 22 16 40 34, .e2 4 21, .e2 6 23, .e2 17 39, .e2 18 33, .e2 24 42]
                            )
                            (
                              .leaf [.c5 4 21 27 23 38, .c5 14 22 16 40 34, .c5 17 29 18 33 39, .e2 6 13, .e2 24 42]
                            )
                        )
                    )
                )
                (
                  .branch 43
                    (
                      .branch 4
                        (
                          .leaf [.c5 10 17 29 18 33, .e2 5 13, .e2 2 40, .e2 14 22, .e2 27 42, .v1 6]
                        )
                        (
                          .branch 26
                            (
                              .leaf [.c5 1 29 32 10 33, .e2 5 38, .e2 2 40, .e2 6 41, .e2 22 37, .e2 27 42]
                            )
                            (
                              .branch 29
                                (
                                  .leaf [.e2 10 33, .e2 41 6, .e2 5 13, .e2 2 38, .e2 14 22, .e2 37 40, .v1 27]
                                )
                                (
                                  .branch 13
                                    (
                                      .leaf [.c5 1 22 37 18 33, .e2 10 17, .e2 14 38, .e2 27 42, .v1 40, .v1 41]
                                    )
                                    (
                                      .leaf [.c5 1 22 37 18 33, .e2 5 38, .e2 2 40, .e2 6 41, .e2 14 32, .e2 10 17, .e2 27 42]
                                    )
                                )
                            )
                        )
                    )
                    (
                      .branch 29
                        (
                          .branch 16
                            (
                              .leaf [.c5 2 13 6 28 38, .e2 24 10, .e2 34 14, .e2 26 4, .e2 37 39, .v1 27]
                            )
                            (
                              .branch 38
                                (
                                  .leaf [.e2 22 37, .e2 24 10, .e2 26 13, .e2 6 41, .e2 33 39, .e2 34 40, .v1 27]
                                )
                                (
                                  .leaf [.c5 2 13 5 34 40, .c5 4 26 14 22 37, .e2 24 10, .e2 27 28, .e2 6 41, .e2 33 39]
                                )
                            )
                        )
                        (
                          .branch 10
                            (
                              .branch 38
                                (
                                  .leaf [.e2 27 42, .e2 39 37, .e2 18 26, .e2 13 6, .e2 41 16, .e2 22 1, .v1 40]
                                )
                                (
                                  .leaf [.c5 1 4 26 14 22, .c5 2 13 5 16 40, .e2 39 37, .e2 18 28, .e2 6 41, .e2 27 42]
                                )
                            )
                            (
                              .branch 4
                                (
                                  .branch 16
                                    (
                                      .leaf [.c5 6 13 35 27 23, .e2 14 34, .e2 18 28, .e2 24 42, .v1 2, .v1 39]
                                    )
                                    (
                                      .leaf [.c5 2 13 5 34 40, .c5 17 28 18 33 39, .e2 6 23, .e2 14 22, .e2 24 42, .e2 27 35]
                                    )
                                )
                                (
                                  .branch 38
                                    (
                                      .branch 33
                                        (
                                          .leaf [.e2 17 26, .e2 21 27, .e2 22 37, .e2 32 13, .e2 6 41, .e2 34 40, .v1 24]
                                        )
                                        (
                                          .leaf [.c5 6 13 32 16 41, .c5 17 26 18 37 39, .e2 21 27, .e2 22 1, .e2 24 42, .e2 34 40]
                                        )
                                    )
                                    (
                                      .branch 40
                                        (
                                          .branch 26
                                            (
                                              .leaf [.c5 6 28 27 35 41, .e2 5 21, .e2 24 42, .e2 33 39, .v1 22, .v1 32]
                                            )
                                            (
                                              .leaf [.c5 5 13 32 14 21, .c5 6 23 27 35 41, .c5 17 28 18 33 39, .e2 24 42, .v1 22]
                                            )
                                        )
                                        (
                                          .branch 26
                                            (
                                              .leaf [.c5 1 22 37 39 33, .c5 6 28 27 35 41, .e2 2 21, .e2 24 42, .e2 32 16, .e2 5 34]
                                            )
                                            (
                                              .branch 16
                                                (
                                                  .leaf [.c5 2 13 35 27 21, .e2 14 34, .e2 23 6, .e2 24 42, .e2 28 18, .e2 37 39, .v1 1]
                                                )
                                                (
                                                  .branch 33
                                                    (
                                                      .leaf [.c5 2 13 32 14 21, .c5 6 23 27 35 41, .e2 5 34, .e2 17 28, .e2 22 37, .v1 24]
                                                    )
                                                    (
                                                      .leaf [.c5 2 13 32 14 21, .c5 6 23 27 35 41, .c5 17 28 18 37 39, .e2 1 22, .e2 5 34, .e2 24 42]
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
            (
              .branch 0
                (
                  .branch 10
                    (
                      .branch 7
                        (
                          .leaf [.c5 16 40 45 39 43, .e2 3 13, .e2 9 14, .e2 15 42, .e2 25 38, .v1 18]
                        )
                        (
                          .leaf [.c5 3 13 9 14 22, .c5 6 15 42 27 25, .c5 16 40 45 39 43, .e2 4 38, .e2 18 29]
                        )
                    )
                    (
                      .branch 43
                        (
                          .branch 7
                            (
                              .leaf [.e2 3 13, .e2 15 42, .e2 17 9, .e2 19 14, .e2 25 38, .e2 40 45, .v1 18]
                            )
                            (
                              .branch 13
                                (
                                  .leaf [.e2 4 38, .e2 15 42, .e2 17 29, .e2 18 33, .e2 22 14, .e2 25 27, .e2 40 45]
                                )
                                (
                                  .leaf [.c5 6 15 42 27 25, .c5 9 17 29 18 33, .e2 3 22, .e2 4 38, .e2 19 14, .e2 40 45]
                                )
                            )
                        )
                        (
                          .branch 29
                            (
                              .branch 14
                                (
                                  .leaf [.e2 15 6, .e2 24 3, .e2 13 20, .e2 39 33, .e2 16 40, .v1 4, .v1 27]
                                )
                                (
                                  .branch 22
                                    (
                                      .leaf [.c5 9 24 45 39 33, .e2 4 38, .e2 19 13, .e2 6 15, .e2 34 40, .v1 27]
                                    )
                                    (
                                      .leaf [.c5 3 13 6 15 34, .c5 9 24 45 39 33, .e2 4 38, .e2 19 16, .e2 20 40, .v1 27]
                                    )
                                )
                            )
                            (
                              .branch 3
                                (
                                  .branch 27
                                    (
                                      .leaf [.c5 9 14 19 16 17, .e2 4 38, .e2 6 15, .e2 18 33, .e2 20 40, .v1 45]
                                    )
                                    (
                                      .leaf [.c5 4 7 6 25 38, .c5 9 14 19 16 17, .e2 18 33, .e2 35 15, .e2 42 20, .e2 40 45]
                                    )
                                )
                                (
                                  .branch 38
                                    (
                                      .branch 42
                                        (
                                          .leaf [.c5 7 22 16 40 34, .e2 6 13, .e2 9 17, .e2 39 45, .v1 18, .v1 21]
                                        )
                                        (
                                          .branch 7
                                            (
                                              .leaf [.c5 9 13 19 16 17, .e2 20 40, .e2 39 45, .v1 15, .v1 18, .v1 21]
                                            )
                                            (
                                              .branch 16
                                                (
                                                  .leaf [.e2 20 13, .e2 6 15, .e2 9 24, .e2 21 27, .e2 39 45, .v1 18, .v1 34]
                                                )
                                                (
                                                  .leaf [.c5 9 17 39 45 24, .e2 18 33, .e2 19 13, .e2 6 15, .e2 21 27, .e2 22 20, .e2 34 40]
                                                )
                                            )
                                        )
                                    )
                                    (
                                      .branch 33
                                        (
                                          .branch 35
                                            (
                                              .leaf [.c5 14 22 20 40 34, .e2 4 21, .e2 6 23, .e2 24 45, .v1 17, .v1 19]
                                            )
                                            (
                                              .leaf [.c5 13 19 14 22 20, .e2 4 21, .e2 24 45, .e2 27 23, .e2 6 15, .e2 34 40, .v1 17]
                                            )
                                        )
                                        (
                                          .branch 27
                                            (
                                              .branch 14
                                                (
                                                  .leaf [.e2 15 6, .e2 13 20, .e2 39 17, .e2 16 40, .v1 4, .v1 18, .v1 24]
                                                )
                                                (
                                                  .branch 16
                                                    (
                                                      .leaf [.e2 20 13, .e2 6 15, .e2 9 24, .e2 39 45, .v1 4, .v1 18, .v1 34]
                                                    )
                                                    (
                                                      .leaf [.c5 9 17 39 45 24, .e2 19 13, .e2 6 15, .e2 22 20, .e2 34 40, .v1 4, .v1 18]
                                                    )
                                                )
                                            )
                                            (
                                              .branch 13
                                                (
                                                  .branch 34
                                                    (
                                                      .leaf [.e2 4 21, .e2 22 16, .e2 17 39, .e2 23 45, .e2 25 24, .v1 18, .v1 42]
                                                    )
                                                    (
                                                      .leaf [.c5 4 7 22 14 21, .c5 16 17 39 45 40, .e2 15 42, .e2 24 25, .v1 18, .v1 23]
                                                    )
                                                )
                                                (
                                                  .branch 24
                                                    (
                                                      .leaf [.c5 14 19 16 40 34, .e2 4 21, .e2 17 39, .e2 20 22, .e2 23 6, .e2 15 35, .v1 18]
                                                    )
                                                    (
                                                      .branch 34
                                                        (
                                                          .leaf [.c5 9 17 39 45 23, .c5 16 19 42 20 22, .e2 4 21, .e2 6 25, .v1 18, .v1 35]
                                                        )
                                                        (
                                                          .leaf [.c5 4 7 22 14 21, .c5 9 17 39 45 23, .c5 16 19 42 20 40, .e2 25 6, .e2 15 35, .v1 18]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
                (
                  .branch 40
                    (
                      .branch 26
                        (
                          .branch 21
                            (
                              .leaf [.c5 6 28 38 35 41, .e2 19 42, .e2 22 7, .e2 24 9, .e2 33 39, .v1 32]
                            )
                            (
                              .branch 35
                                (
                                  .leaf [.c5 3 22 7 6 28, .e2 19 42, .e2 24 9, .e2 33 39, .v1 5, .v1 32]
                                )
                                (
                                  .branch 24
                                    (
                                      .leaf [.e2 5 38, .e2 27 28, .e2 6 41, .e2 29 32, .e2 33 39, .v1 19, .v1 22]
                                    )
                                    (
                                      .branch 7
                                        (
                                          .leaf [.e2 5 38, .e2 32 10, .e2 19 42, .e2 41 3, .e2 28 43, .v1 9, .v1 39]
                                        )
                                        (
                                          .leaf [.c5 10 19 42 29 32, .e2 5 38, .e2 9 33, .e2 22 3, .e2 27 28, .e2 6 41, .e2 39 43]
                                        )
                                    )
                                )
                            )
                        )
                        (
                          .branch 23
                            (
                              .branch 32
                                (
                                  .leaf [.c5 17 28 18 33 39, .e2 5 21, .e2 19 42, .e2 22 7, .e2 24 25, .e2 35 41]
                                )
                                (
                                  .branch 19
                                    (
                                      .leaf [.c5 17 28 18 33 39, .e2 5 21, .e2 15 35, .e2 22 7, .e2 4 41, .e2 24 25]
                                    )
                                    (
                                      .leaf [.c5 4 7 22 14 21, .c5 17 28 18 33 39, .e2 5 13, .e2 25 24, .e2 41 35, .e2 15 42]
                                    )
                                )
                            )
                            (
                              .branch 35
                                (
                                  .branch 33
                                    (
                                      .leaf [.e2 5 21, .e2 4 32, .e2 6 28, .e2 19 14, .e2 22 3, .v1 17, .v1 24]
                                    )
                                    (
                                      .branch 24
                                        (
                                          .leaf [.e2 5 21, .e2 4 32, .e2 6 28, .e2 17 39, .e2 19 14, .v1 18, .v1 22]
                                        )
                                        (
                                          .branch 22
                                            (
                                              .leaf [.e2 5 21, .e2 4 32, .e2 9 17, .e2 18 28, .e2 6 25, .e2 19 42, .v1 39]
                                            )
                                            (
                                              .leaf [.e2 5 21, .e2 18 28, .e2 3 39, .e2 17 9, .e2 25 6, .e2 7 4, .e2 32 14, .e2 19 42]
                                            )
                                        )
                                    )
                                )
                                (
                                  .branch 21
                                    (
                                      .branch 6
                                        (
                                          .leaf [.e2 18 33, .e2 19 42, .e2 24 9, .e2 17 39, .v1 22, .v1 32, .v1 38]
                                        )
                                        (
                                          .leaf [.c5 9 13 19 42 24, .c5 17 28 18 33 39, .e2 7 22, .e2 15 32, .e2 25 38, .v1 41]
                                        )
                                    )
                                    (
                                      .branch 33
                                        (
                                          .branch 28
                                            (
                                              .leaf [.e2 5 13, .e2 15 32, .e2 4 41, .e2 19 14, .v1 22, .v1 24, .v1 29]
                                            )
                                            (
                                              .leaf [.c5 3 13 19 14 22, .c5 4 32 15 6 41, .e2 5 38, .e2 17 29, .e2 24 43, .v1 27]
                                            )
                                        )
                                        (
                                          .branch 32
                                            (
                                              .branch 28
                                                (
                                                  .leaf [.e2 9 24, .e2 7 22, .e2 19 42, .v1 5, .v1 25, .v1 39, .v1 41]
                                                )
                                                (
                                                  .leaf [.c5 3 22 7 6 41, .c5 9 17 39 43 24, .e2 5 38, .e2 19 42, .e2 25 27, .v1 18]
                                                )
                                            )
                                            (
                                              .branch 28
                                                (
                                                  .leaf [.c5 7 22 14 9 24, .e2 4 41, .e2 5 13, .e2 10 19, .e2 15 42, .e2 25 29, .v1 39]
                                                )
                                                (
                                                  .branch 24
                                                    (
                                                      .leaf [.c5 5 13 19 14 38, .e2 4 41, .e2 6 15, .e2 18 29, .e2 17 39, .v1 22, .v1 27]
                                                    )
                                                    (
                                                      .branch 13
                                                        (
                                                          .leaf [.c5 4 7 22 14 38, .e2 10 17, .e2 15 42, .e2 18 29, .e2 25 27, .e2 39 43, .v1 41]
                                                        )
                                                        (
                                                          .leaf [.c5 3 22 7 4 41, .c5 6 15 42 27 25, .c5 9 14 19 10 17, .e2 5 38, .e2 18 29, .e2 39 43]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                    (
                      .branch 10
                        (
                          .branch 6
                            (
                              .branch 14
                                (
                                  .leaf [.c5 1 4 37 18 29, .e2 3 39, .e2 5 16, .e2 27 42, .v1 2, .v1 43]
                                )
                                (
                                  .leaf [.c5 1 4 26 18 29, .c5 3 22 16 43 39, .e2 2 38, .e2 5 45, .e2 9 37, .e2 27 42]
                                )
                            )
                            (
                              .branch 26
                                (
                                  .branch 39
                                    (
                                      .leaf [.c5 1 22 11 42 29, .c5 2 7 27 28 38, .e2 5 16, .v1 9, .v1 41]
                                    )
                                    (
                                      .leaf [.c5 1 22 11 42 29, .c5 2 7 27 8 38, .c5 3 28 43 16 41, .e2 5 45, .e2 9 37]
                                    )
                                )
                                (
                                  .branch 37
                                    (
                                      .leaf [.c5 2 7 27 8 38, .c5 3 13 5 16 41, .e2 1 29, .e2 11 42, .e2 14 45, .e2 28 43]
                                    )
                                    (
                                      .branch 38
                                        (
                                          .leaf [.c5 1 15 42 11 22, .c5 3 39 43 16 41, .e2 9 13, .e2 18 29, .e2 7 27, .v1 45]
                                        )
                                        (
                                          .branch 28
                                            (
                                              .branch 22
                                                (
                                                  .leaf [.e2 2 13, .e2 4 41, .e2 8 39, .e2 15 42, .e2 25 29, .v1 5, .v1 9]
                                                )
                                                (
                                                  .leaf [.c5 1 4 11 42 15, .e2 8 39, .e2 14 9, .e2 25 29, .e2 7 2, .e2 13 5, .e2 16 41]
                                                )
                                            )
                                            (
                                              .branch 22
                                                (
                                                  .leaf [.c5 8 18 29 25 27, .e2 2 13, .e2 4 41, .e2 5 45, .e2 15 42, .e2 39 43, .v1 9]
                                                )
                                                (
                                                  .branch 13
                                                    (
                                                      .leaf [.c5 1 4 11 42 15, .c5 7 27 8 18 29, .e2 14 45, .e2 39 43, .e2 16 41, .v1 25]
                                                    )
                                                    (
                                                      .branch 29
                                                        (
                                                          .leaf [.c5 3 39 43 16 41, .e2 4 11, .e2 5 45, .e2 8 27, .e2 9 14, .v1 2, .v1 15]
                                                        )
                                                        (
                                                          .leaf [.c5 1 4 11 42 15, .c5 3 39 43 16 41, .e2 2 7, .e2 5 45, .e2 9 14, .e2 18 8, .e2 25 27]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                        (
                          .branch 7
                            (
                              .branch 13
                                (
                                  .branch 39
                                    (
                                      .leaf [.e2 1 15, .e2 11 42, .e2 16 41, .e2 18 28, .e2 21 14, .e2 23 38, .v1 25]
                                    )
                                    (
                                      .leaf [.c5 8 18 37 25 38, .c5 14 21 43 23 45, .e2 1 15, .e2 11 42, .e2 28 17, .e2 16 41]
                                    )
                                )
                                (
                                  .branch 38
                                    (
                                      .leaf [.c5 1 15 32 16 19, .c5 3 21 43 20 41, .c5 9 17 26 18 37, .e2 11 42, .e2 39 45]
                                    )
                                    (
                                      .branch 26
                                        (
                                          .branch 41
                                            (
                                              .leaf [.c5 5 21 43 28 45, .e2 1 19, .e2 8 39, .e2 9 37, .e2 11 42, .v1 32]
                                            )
                                            (
                                              .leaf [.c5 3 21 5 45 28, .c5 11 35 43 20 42, .e2 1 19, .e2 8 39, .e2 9 37, .e2 16 32]
                                            )
                                        )
                                        (
                                          .branch 43
                                            (
                                              .leaf [.c5 1 15 32 14 19, .e2 3 41, .e2 5 45, .e2 8 18, .e2 11 42, .e2 17 9, .e2 25 37]
                                            )
                                            (
                                              .branch 45
                                                (
                                                  .leaf [.c5 1 15 32 16 19, .c5 11 35 41 20 42, .e2 3 21, .e2 8 18, .e2 17 9, .e2 25 37]
                                                )
                                                (
                                                  .branch 16
                                                    (
                                                      .leaf [.c5 3 21 14 9 23, .e2 1 15, .e2 20 42, .e2 11 35, .e2 25 37, .e2 28 18, .e2 8 39]
                                                    )
                                                    (
                                                      .branch 3
                                                        (
                                                          .leaf [.c5 1 15 32 14 19, .e2 8 18, .e2 17 9, .e2 20 42, .e2 11 35, .e2 25 37, .v1 5]
                                                        )
                                                        (
                                                          .leaf [.c5 1 15 32 14 19, .c5 8 18 28 17 39, .c5 11 35 41 20 42, .e2 5 21, .e2 23 9, .e2 25 37]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                            (
                              .branch 13
                                (
                                  .branch 29
                                    (
                                      .branch 43
                                        (
                                          .leaf [.c5 4 11 22 14 38, .e2 8 27, .e2 15 37, .v1 33, .v1 41, .v1 45]
                                        )
                                        (
                                          .leaf [.c5 4 11 22 14 38, .c5 8 24 45 28 27, .e2 34 15, .e2 37 39, .e2 33 16, .v1 41]
                                        )
                                    )
                                    (
                                      .branch 43
                                        (
                                          .branch 38
                                            (
                                              .leaf [.c5 1 15 37 18 33, .e2 22 11, .e2 27 42, .v1 17, .v1 41, .v1 45]
                                            )
                                            (
                                              .leaf [.c5 1 4 11 42 15, .c5 8 18 33 25 27, .e2 37 22, .e2 14 45, .v1 17, .v1 41]
                                            )
                                        )
                                        (
                                          .branch 38
                                            (
                                              .branch 33
                                                (
                                                  .leaf [.e2 11 22, .e2 21 27, .e2 24 45, .e2 34 15, .v1 17, .v1 37, .v1 41]
                                                )
                                                (
                                                  .leaf [.c5 1 15 42 11 22, .e2 18 37, .e2 21 27, .e2 24 45, .e2 39 17, .e2 16 41, .v1 34]
                                                )
                                            )
                                            (
                                              .branch 33
                                                (
                                                  .leaf [.c5 4 11 22 14 21, .c5 8 24 45 23 27, .e2 17 28, .e2 34 15, .v1 37, .v1 41]
                                                )
                                                (
                                                  .branch 37
                                                    (
                                                      .leaf [.c5 8 24 45 23 27, .e2 11 42, .e2 21 14, .e2 28 17, .e2 16 41, .v1 1, .v1 34]
                                                    )
                                                    (
                                                      .branch 42
                                                        (
                                                          .leaf [.c5 1 4 21 14 22, .c5 8 18 28 17 39, .e2 16 41, .e2 23 45, .v1 25, .v1 34]
                                                        )
                                                        (
                                                          .leaf [.c5 1 4 21 14 22, .c5 8 18 28 17 39, .c5 23 27 25 24 45, .e2 15 34, .e2 16 41, .v1 11]
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                                (
                                  .branch 16
                                    (
                                      .branch 23
                                        (
                                          .branch 37
                                            (
                                              .leaf [.e2 2 21, .e2 8 24, .e2 14 34, .e2 20 42, .e2 11 35, .v1 1, .v1 28]
                                            )
                                            (
                                              .leaf [.c5 1 4 11 35 15, .e2 2 21, .e2 14 34, .e2 20 42, .e2 25 24, .e2 28 18, .e2 8 39]
                                            )
                                        )
                                        (
                                          .branch 28
                                            (
                                              .branch 15
                                                (
                                                  .leaf [.e2 2 21, .e2 4 11, .e2 14 9, .e2 29 25, .e2 24 8, .v1 20, .v1 39]
                                                )
                                                (
                                                  .leaf [.c5 1 4 11 35 29, .c5 8 24 9 37 39, .e2 2 21, .e2 20 42, .e2 25 26, .e2 14 34]
                                                )
                                            )
                                            (
                                              .branch 25
                                                (
                                                  .branch 21
                                                    (
                                                      .leaf [.e2 1 15, .e2 18 8, .e2 20 42, .e2 11 35, .e2 39 45, .v1 9, .v1 34]
                                                    )
                                                    (
                                                      .leaf [.c5 1 4 11 35 15, .c5 3 34 14 45 39, .e2 8 18, .e2 20 42, .v1 2, .v1 9]
                                                    )
                                                )
                                                (
                                                  .branch 15
                                                    (
                                                      .leaf [.c5 2 21 27 8 38, .e2 4 11, .e2 18 29, .e2 3 24, .e2 9 14, .e2 39 45, .v1 20]
                                                    )
                                                    (
                                                      .branch 4
                                                        (
                                                          .leaf [.c5 3 24 9 14 34, .c5 8 18 29 35 27, .e2 20 42, .e2 39 45, .v1 2, .v1 6]
                                                        )
                                                        (
                                                          .branch 8
                                                            (
                                                              .leaf [.e2 1 29, .e2 2 21, .e2 3 34, .e2 20 42, .e2 11 35, .e2 26 14, .e2 9 37, .v1 45]
                                                            )
                                                            (
                                                              .branch 24
                                                                (
                                                                  .leaf [.c5 2 21 27 35 38, .e2 1 29, .e2 6 11, .e2 34 14, .e2 26 18, .e2 37 39, .v1 20]
                                                                )
                                                                (
                                                                  .leaf [.c5 2 21 27 35 38, .c5 3 34 14 45 39, .e2 1 29, .e2 6 11, .e2 9 37, .e2 18 26, .e2 20 42]
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                    (
                                      .branch 38
                                        (
                                          .branch 42
                                            (
                                              .leaf [.c5 9 17 26 18 37, .e2 1 22, .e2 6 41, .e2 45 39, .e2 3 21, .e2 34 43, .v1 32]
                                            )
                                            (
                                              .branch 39
                                                (
                                                  .branch 15
                                                    (
                                                      .leaf [.e2 9 24, .e2 11 22, .e2 18 29, .e2 20 41, .e2 21 27, .v1 19]
                                                    )
                                                    (
                                                      .leaf [.c5 6 11 22 20 41, .e2 9 24, .e2 19 1, .e2 26 18, .e2 27 21, .e2 29 32, .v1 34]
                                                    )
                                                )
                                                (
                                                  .branch 43
                                                    (
                                                      .branch 37
                                                        (
                                                          .leaf [.e2 3 41, .e2 6 11, .e2 26 17, .e2 32 29, .e2 1 33, .v1 27, .v1 45]
                                                        )
                                                        (
                                                          .branch 1
                                                            (
                                                              .leaf [.e2 3 41, .e2 6 11, .e2 9 17, .e2 18 26, .v1 27, .v1 32, .v1 45]
                                                            )
                                                            (
                                                              .branch 29
                                                                (
                                                                  .leaf [.c5 3 22 11 6 41, .e2 9 33, .e2 15 26, .v1 19, .v1 27, .v1 45]
                                                                )
                                                                (
                                                                  .leaf [.c5 3 22 11 6 41, .c5 9 17 26 18 33, .e2 15 32, .v1 19, .v1 27, .v1 45]
                                                                )
                                                            )
                                                        )
                                                    )
                                                    (
                                                      .branch 37
                                                        (
                                                          .leaf [.e2 11 6, .e2 20 41, .e2 26 17, .e2 27 21, .e2 32 29, .e2 1 33, .e2 34 3, .e2 24 45]
                                                        )
                                                        (
                                                          .branch 1
                                                            (
                                                              .leaf [.e2 11 6, .e2 18 26, .e2 17 9, .e2 20 41, .e2 27 21, .e2 34 3, .e2 24 45, .v1 32]
                                                            )
                                                            (
                                                              .branch 3
                                                                (
                                                                  .branch 29
                                                                    (
                                                                      .leaf [.e2 9 33, .e2 11 6, .e2 15 26, .v1 19, .v1 20, .v1 27, .v1 45]
                                                                    )
                                                                    (
                                                                      .leaf [.c5 9 17 26 18 33, .e2 11 6, .e2 15 32, .v1 19, .v1 20, .v1 27, .v1 45]
                                                                    )
                                                                )
                                                                (
                                                                  .leaf [.c5 6 11 22 20 41, .c5 9 17 26 18 33, .e2 24 45, .e2 27 21, .e2 29 32, .e2 15 34, .v1 19]
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                        (
                                          .branch 42
                                            (
                                              .branch 28
                                                (
                                                  .branch 32
                                                    (
                                                      .leaf [.c5 9 23 26 25 37, .e2 1 22, .e2 2 21, .e2 5 34, .e2 8 39, .e2 35 41]
                                                    )
                                                    (
                                                      .leaf [.c5 1 4 21 14 22, .c5 9 23 26 25 37, .e2 5 34, .e2 8 39, .e2 35 41, .v1 2]
                                                    )
                                                )
                                                (
                                                  .branch 39
                                                    (
                                                      .branch 4
                                                        (
                                                          .leaf [.e2 5 34, .e2 22 14, .e2 9 23, .e2 6 25, .v1 2, .v1 18, .v1 35]
                                                        )
                                                        (
                                                          .leaf [.e2 1 22, .e2 2 21, .e2 5 34, .e2 18 26, .e2 25 6, .e2 23 9, .e2 14 32, .e2 35 41]
                                                        )
                                                    )
                                                    (
                                                      .branch 14
                                                        (
                                                          .leaf [.c5 3 23 43 35 41, .c5 6 8 18 37 25, .e2 1 4, .v1 2, .v1 5, .v1 17]
                                                        )
                                                        (
                                                          .branch 23
                                                            (
                                                              .leaf [.e2 2 21, .e2 5 34, .e2 8 18, .e2 25 37, .e2 22 1, .e2 32 4, .e2 35 41, .v1 17]
                                                            )
                                                            (
                                                              .branch 4
                                                                (
                                                                  .leaf [.e2 9 17, .e2 18 8, .e2 6 25, .e2 22 3, .e2 35 43, .e2 34 5, .v1 2, .v1 45]
                                                                )
                                                                (
                                                                  .branch 37
                                                                    (
                                                                      .branch 21
                                                                        (
                                                                          .leaf [.e2 8 6, .e2 17 26, .e2 35 41, .v1 1, .v1 32, .v1 34, .v1 45]
                                                                        )
                                                                        (
                                                                          .leaf [.c5 3 34 43 35 41, .e2 5 45, .e2 6 8, .e2 17 26, .v1 1, .v1 2, .v1 32]
                                                                        )
                                                                    )
                                                                    (
                                                                      .branch 21
                                                                        (
                                                                          .leaf [.c5 6 8 18 26 25, .e2 1 22, .e2 9 17, .e2 35 41, .v1 32, .v1 34, .v1 45]
                                                                        )
                                                                        (
                                                                          .leaf [.c5 3 34 43 35 41, .c5 6 8 18 26 25, .e2 1 22, .e2 5 45, .e2 9 17, .v1 2, .v1 32]
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                            (
                                              .branch 43
                                                (
                                                  .branch 37
                                                    (
                                                      .leaf [.c5 14 26 17 29 32, .e2 1 33, .e2 3 41, .e2 5 45, .e2 11 6, .e2 8 27, .v1 2]
                                                    )
                                                    (
                                                      .branch 26
                                                        (
                                                          .leaf [.c5 3 22 11 6 41, .e2 5 45, .e2 8 27, .e2 9 33, .e2 19 1, .e2 29 32, .v1 2]
                                                        )
                                                        (
                                                          .branch 1
                                                            (
                                                              .leaf [.e2 3 41, .e2 5 45, .e2 11 6, .e2 17 9, .e2 14 32, .e2 18 8, .e2 25 27, .v1 2]
                                                            )
                                                            (
                                                              .branch 29
                                                                (
                                                                  .leaf [.c5 3 22 11 4 41, .e2 5 45, .e2 15 6, .e2 8 27, .e2 19 14, .e2 9 33, .v1 2]
                                                                )
                                                                (
                                                                  .branch 6
                                                                    (
                                                                      .leaf [.e2 3 22, .e2 4 32, .e2 5 45, .e2 17 9, .e2 14 19, .e2 18 33, .v1 2, .v1 27]
                                                                    )
                                                                    (
                                                                      .leaf [.c5 3 22 11 4 41, .c5 8 18 33 25 27, .e2 5 45, .e2 15 32, .e2 17 9, .e2 14 19, .v1 2]
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                                (
                                                  .branch 14
                                                    (
                                                      .branch 6
                                                        (
                                                          .branch 29
                                                            (
                                                              .leaf [.e2 4 37, .e2 24 3, .e2 33 39, .v1 2, .v1 5, .v1 20, .v1 27]
                                                            )
                                                            (
                                                              .leaf [.c5 1 4 37 18 33, .e2 17 39, .e2 3 24, .e2 27 35, .v1 2, .v1 5, .v1 20]
                                                            )
                                                        )
                                                        (
                                                          .branch 29
                                                            (
                                                              .leaf [.c5 3 24 8 27 28, .e2 11 4, .e2 15 37, .e2 20 41, .e2 33 39, .v1 2, .v1 5]
                                                            )
                                                            (
                                                              .branch 39
                                                                (
                                                                  .leaf [.c5 1 4 11 35 15, .e2 18 28, .e2 20 41, .e2 23 27, .e2 24 25, .v1 2, .v1 5]
                                                                )
                                                                (
                                                                  .branch 37
                                                                    (
                                                                      .leaf [.c5 3 23 27 8 24, .e2 1 33, .e2 11 35, .e2 17 28, .e2 20 41, .v1 2, .v1 5]
                                                                    )
                                                                    (
                                                                      .branch 3
                                                                        (
                                                                          .leaf [.c5 1 4 11 35 15, .c5 8 18 33 25 27, .v1 2, .v1 5, .v1 17, .v1 20]
                                                                        )
                                                                        (
                                                                          .leaf [.c5 1 4 11 35 15, .c5 8 18 33 25 24, .e2 17 28, .e2 20 41, .e2 23 27, .v1 2, .v1 5]
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                    (
                                                      .branch 37
                                                        (
                                                          .branch 23
                                                            (
                                                              .leaf [.e2 1 33, .e2 2 21, .e2 5 34, .e2 8 24, .e2 11 35, .e2 17 28, .e2 20 41, .v1 32]
                                                            )
                                                            (
                                                              .branch 28
                                                                (
                                                                  .leaf [.e2 2 21, .e2 5 34, .e2 8 24, .e2 11 35, .e2 20 41, .e2 32 29, .e2 1 33, .v1 26]
                                                                )
                                                                (
                                                                  .branch 3
                                                                    (
                                                                      .leaf [.c5 6 8 27 35 11, .e2 5 45, .e2 26 17, .e2 32 29, .e2 1 33, .v1 2, .v1 20]
                                                                    )
                                                                    (
                                                                      .leaf [.c5 6 8 27 35 11, .e2 2 21, .e2 20 41, .e2 24 45, .e2 5 34, .e2 26 17, .e2 32 29, .e2 1 33]
                                                                    )
                                                                )
                                                            )
                                                        )
                                                        (
                                                          .branch 1
                                                            (
                                                              .branch 28
                                                                (
                                                                  .leaf [.c5 9 23 26 25 24, .e2 2 21, .e2 5 34, .e2 8 39, .e2 11 35, .e2 20 41, .v1 32]
                                                                )
                                                                (
                                                                  .branch 23
                                                                    (
                                                                      .leaf [.e2 2 21, .e2 5 34, .e2 11 35, .e2 17 39, .e2 18 8, .e2 20 41, .e2 24 25, .v1 32]
                                                                    )
                                                                    (
                                                                      .branch 24
                                                                        (
                                                                          .leaf [.e2 2 21, .e2 5 34, .e2 18 26, .e2 17 39, .e2 20 41, .e2 6 11, .e2 27 35, .v1 32]
                                                                        )
                                                                        (
                                                                          .branch 27
                                                                            (
                                                                              .leaf [.c5 3 34 5 45 39, .e2 9 17, .e2 11 6, .e2 18 26, .e2 20 41, .v1 2, .v1 32]
                                                                            )
                                                                            (
                                                                              .branch 39
                                                                                (
                                                                                  .leaf [.e2 2 21, .e2 5 34, .e2 18 26, .e2 20 41, .e2 25 6, .e2 11 35, .v1 9, .v1 32]
                                                                                )
                                                                                (
                                                                                  .leaf [.c5 6 8 18 26 25, .e2 2 21, .e2 9 17, .e2 11 35, .e2 20 41, .e2 3 34, .e2 5 45, .v1 32]
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                            (
                                                              .branch 23
                                                                (
                                                                  .branch 4
                                                                    (
                                                                      .branch 39
                                                                        (
                                                                          .leaf [.e2 5 34, .e2 15 35, .e2 18 28, .e2 20 22, .e2 24 25, .v1 2, .v1 19]
                                                                        )
                                                                        (
                                                                          .leaf [.c5 8 18 33 25 24, .e2 5 34, .e2 15 35, .e2 17 28, .e2 20 22, .v1 2, .v1 19]
                                                                        )
                                                                    )
                                                                    (
                                                                      .branch 39
                                                                        (
                                                                          .leaf [.c5 11 22 20 41 35, .e2 2 21, .e2 5 34, .e2 15 32, .e2 18 28, .e2 24 25, .v1 19]
                                                                        )
                                                                        (
                                                                          .leaf [.c5 8 18 33 25 24, .c5 11 22 20 41 35, .e2 2 21, .e2 5 34, .e2 15 32, .e2 17 28, .v1 19]
                                                                        )
                                                                    )
                                                                )
                                                                (
                                                                  .branch 28
                                                                    (
                                                                      .branch 4
                                                                        (
                                                                          .leaf [.c5 8 24 9 33 39, .e2 5 34, .e2 15 35, .e2 20 22, .e2 25 29, .v1 2, .v1 19]
                                                                        )
                                                                        (
                                                                          .leaf [.c5 8 24 9 33 39, .c5 11 22 20 41 35, .c5 15 26 25 29 32, .e2 2 21, .e2 5 34, .v1 19]
                                                                        )
                                                                    )
                                                                    (
                                                                      .branch 25
                                                                        (
                                                                          .branch 3
                                                                            (
                                                                              .leaf [.c5 4 11 35 15 32, .e2 5 45, .e2 8 18, .e2 9 17, .v1 2, .v1 19, .v1 20]
                                                                            )
                                                                            (
                                                                              .branch 4
                                                                                (
                                                                                  .leaf [.e2 9 17, .e2 18 8, .e2 20 22, .e2 35 15, .e2 34 5, .e2 39 45, .v1 2, .v1 19]
                                                                                )
                                                                                (
                                                                                  .leaf [.c5 11 22 20 41 35, .e2 2 21, .e2 9 17, .e2 18 8, .e2 32 15, .e2 34 5, .e2 39 45, .v1 19]
                                                                                )
                                                                            )
                                                                        )
                                                                        (
                                                                          .branch 21
                                                                            (
                                                                              .branch 15
                                                                                (
                                                                                  .leaf [.c5 8 18 33 9 24, .e2 11 22, .e2 17 39, .e2 20 41, .v1 19, .v1 45]
                                                                                )
                                                                                (
                                                                                  .branch 39
                                                                                    (
                                                                                      .leaf [.c5 6 11 22 20 41, .e2 9 24, .e2 18 26, .v1 19, .v1 32, .v1 34, .v1 35]
                                                                                    )
                                                                                    (
                                                                                      .branch 8
                                                                                        (
                                                                                          .leaf [.c5 11 22 20 41 35, .e2 26 17, .e2 9 33, .v1 19, .v1 32, .v1 34, .v1 45]
                                                                                        )
                                                                                        (
                                                                                          .leaf [.c5 6 11 22 20 41, .c5 9 17 26 18 33, .e2 24 45, .v1 19, .v1 32, .v1 34, .v1 35]
                                                                                        )
                                                                                    )
                                                                                )
                                                                            )
                                                                            (
                                                                              .branch 17
                                                                                (
                                                                                  .branch 41
                                                                                    (
                                                                                      .leaf [.e2 11 22, .e2 27 8, .e2 18 33, .e2 24 45, .e2 5 34, .e2 15 32, .v1 2, .v1 19]
                                                                                    )
                                                                                    (
                                                                                      .branch 15
                                                                                        (
                                                                                          .leaf [.e2 4 11, .e2 5 45, .e2 20 22, .e2 3 24, .e2 27 8, .e2 18 33, .v1 2, .v1 19]
                                                                                        )
                                                                                        (
                                                                                          .leaf [.c5 3 24 45 5 34, .c5 6 8 27 35 11, .e2 4 32, .e2 18 33, .e2 20 22, .v1 2, .v1 19]
                                                                                        )
                                                                                    )
                                                                                )
                                                                                (
                                                                                  .branch 41
                                                                                    (
                                                                                      .branch 8
                                                                                        (
                                                                                          .leaf [.e2 9 33, .e2 11 22, .e2 26 15, .e2 29 32, .e2 34 5, .v1 2, .v1 19, .v1 45]
                                                                                        )
                                                                                        (
                                                                                          .leaf [.c5 9 24 45 39 33, .c5 15 26 18 29 32, .e2 5 34, .e2 11 22, .v1 2, .v1 19, .v1 27]
                                                                                        )
                                                                                    )
                                                                                    (
                                                                                      .branch 15
                                                                                        (
                                                                                          .leaf [.c5 3 24 9 33 39, .e2 4 11, .e2 5 45, .e2 20 22, .e2 27 8, .e2 18 29, .v1 2, .v1 19]
                                                                                        )
                                                                                        (
                                                                                          .branch 8
                                                                                            (
                                                                                              .leaf [.c5 4 11 35 29 32, .e2 9 33, .e2 20 22, .e2 3 34, .e2 5 45, .v1 2, .v1 19, .v1 26]
                                                                                            )
                                                                                            (
                                                                                              .branch 11
                                                                                                (
                                                                                                  .branch 45
                                                                                                    (
                                                                                                      .leaf [.e2 3 34, .e2 9 33, .e2 26 18, .e2 29 32, .v1 2, .v1 19, .v1 20, .v1 27]
                                                                                                    )
                                                                                                    (
                                                                                                      .leaf [.c5 3 24 9 33 39, .e2 5 34, .e2 26 18, .e2 29 32, .v1 2, .v1 19, .v1 20, .v1 27]
                                                                                                    )
                                                                                                )
                                                                                                (
                                                                                                  .branch 3
                                                                                                    (
                                                                                                      .leaf [.c5 4 26 18 29 32, .e2 5 45, .e2 9 33, .e2 27 35, .v1 2, .v1 6, .v1 19, .v1 20]
                                                                                                    )
                                                                                                    (
                                                                                                      .leaf [.c5 4 26 18 29 32, .c5 9 24 45 39 33, .e2 5 34, .e2 20 22, .e2 27 35, .v1 2, .v1 6, .v1 19]
                                                                                                    )
                                                                                                )
                                                                                            )
                                                                                        )
                                                                                    )
                                                                                )
                                                                            )
                                                                        )
                                                                    )
                                                                )
                                                            )
                                                        )
                                                    )
                                                )
                                            )
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )

def e151_rem_0 : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 29, 30, 31, 33, 34, 35, 37, 38, 42, 43, 44, 45]
def e151_rem_1 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45]
def e151_rem_00 : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 25, 27, 29, 30, 33, 37, 38, 42, 44, 45]
def e151_rem_01 : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 27, 29, 30, 31, 33, 34, 35, 37, 38, 42, 44, 45]
def e151_rem_10 : List Nat := [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 35, 37, 38, 40, 41, 42, 43, 45]
def e151_rem_11 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45]

lemma e151_ok_00 : e151_checkCert e151_cert_00 e151_rem_00 9 = true := by decide
lemma e151_ok_01 : e151_checkCert e151_cert_01 e151_rem_01 10 = true := by decide
lemma e151_ok_10 : e151_checkCert e151_cert_10 e151_rem_10 10 = true := by decide
lemma e151_ok_11 : e151_checkCert e151_cert_11 e151_rem_11 11 = true := by decide

lemma e151_rem_0_eq :
    (List.range 46).filter (fun x => x != 36 && !e151_adj 36 x) = e151_rem_0 := by decide

lemma e151_rem_1_eq :
    (List.range 46).filter (fun x => x != 36) = e151_rem_1 := by decide

lemma e151_rem_00_eq :
    e151_rem_0.filter (fun x => x != 43 && !e151_adj 43 x) = e151_rem_00 := by decide

lemma e151_rem_01_eq :
    e151_rem_0.filter (fun x => x != 43) = e151_rem_01 := by decide

lemma e151_rem_10_eq :
    e151_rem_1.filter (fun x => x != 44 && !e151_adj 44 x) = e151_rem_10 := by decide

lemma e151_rem_11_eq :
    e151_rem_1.filter (fun x => x != 44) = e151_rem_11 := by decide

lemma e151_ok_0 :
    e151_checkCert (.branch 43 e151_cert_00 e151_cert_01) e151_rem_0 10 = true := by
  dsimp only [e151_checkCert]
  rw [e151_rem_00_eq, e151_rem_01_eq]
  norm_num [e151_ok_00, e151_ok_01]

lemma e151_ok_1 :
    e151_checkCert (.branch 44 e151_cert_10 e151_cert_11) e151_rem_1 11 = true := by
  dsimp only [e151_checkCert]
  rw [e151_rem_10_eq, e151_rem_11_eq]
  norm_num [e151_ok_10, e151_ok_11]

def e151_cert : E151Cert :=
  .branch 36
    (.branch 43 e151_cert_00 e151_cert_01)
    (.branch 44 e151_cert_10 e151_cert_11)

lemma e151_cert_ok : e151_checkCert e151_cert (List.range 46) 11 = true := by
  dsimp only [e151_cert, e151_checkCert]
  rw [e151_rem_0_eq, e151_rem_1_eq]
  norm_num [e151_ok_0, e151_ok_1]
  rw [e151_rem_00_eq, e151_rem_01_eq, e151_rem_10_eq, e151_rem_11_eq]
  exact ⟨⟨e151_ok_00, e151_ok_01⟩, e151_ok_10, e151_ok_11⟩

lemma e151_graph_no_indep11 : ∀ s : Finset (Fin 46), ¬ e151_graph.IsNIndepSet 11 s := by
  intro s hs
  exact e151_checkCert_sound e151_cert (List.range 46) 11 e151_cert_ok s hs.isIndepSet
    (fun x _ => List.mem_range.mpr x.2) hs.card_eq.ge

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H4_R1.H3 := by
  intro m hm
  by_contra! hm46
  have hle : m ≤ 46 := by omega
  let F : SimpleGraph (Fin m) := e151_graph.comap (Fin.castLE hle)
  have hF_tri : F.CliqueFree 3 := by
    intro t ht
    apply e151_graph_triFree (t.image (Fin.castLE hle))
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have hab : a ≠ b := fun h => huv (by rw [h])
      exact ht.isClique ha hb hab
    · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), ht.card_eq]
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R3.H_attained F hF_tri
  rw [hm] at hs
  apply e151_graph_no_indep11 (s.image (Fin.castLE hle))
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    exact hs.isIndepSet ha hb hab
  · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), hs.card_eq]
