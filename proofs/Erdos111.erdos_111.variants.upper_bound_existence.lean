import FormalConjectures.ErdosProblems.«111»

section
open Cardinal Ordinal Set Filter SimpleGraph Finset
open scoped Cardinal Ordinal Classical

private abbrev Lv := (ω₁ : Ordinal.{0}).ToType
private noncomputable def L0 : Lv := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos _⟩
private noncomputable def nx (i : Lv) : Lv :=
  Ordinal.ToType.mk ⟨Order.succ i.toOrd.val, (isSuccLimit_omega 1).succ_lt (show i.toOrd.val < (ω₁ : Ordinal.{0}) from i.toOrd.property)⟩
private lemma nxv (i : Lv) : (nx i).toOrd.val = Order.succ i.toOrd.val := by simp [nx, Ordinal.ToType.toOrd]

private abbrev Bl (i : Lv) := (ℶ_ i.toOrd.val).out
private abbrev Dm := (i : Lv) × Bl i
private abbrev Pf (i : Lv) := {d : Dm // d.1 ≤ i}

private lemma lmk : #Lv = ℵ₁ := by rw [mk_toType, card_omega]
private lemma ble (i : Lv) : ℶ_ i.toOrd.val ≤ #Dm := by
  rw [← mk_out (ℶ_ i.toOrd.val)]; exact mk_le_of_injective (f := fun x : Bl i => (⟨i, x⟩ : Dm)) fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
private lemma a1n (i : Lv) : ℵ₁ ≤ ℶ_ (nx i).toOrd.val := by rw [nxv]; exact (aleph_le_beth 1).trans (beth_le_beth.2 (by simp))

private lemma psl (i : Lv) : #(Set (Pf i)) ≤ #Dm := by
  have hpref : #(Pf i) ≤ ℶ_ (nx i).toOrd.val := by
    let emb {j : Lv} (hj : j ≤ i) : Bl j ↪ Bl i := Classical.choice <| (le_def _ _).1 <| by
      rw [mk_out, mk_out]; exact beth_le_beth.2 (Ordinal.ToType.mk.symm.monotone hj)
    have hinj : Function.Injective (fun x : Pf i => (x.1.1, emb x.2 x.1.2)) := by
      rintro ⟨⟨j, x⟩, hx⟩ ⟨⟨k, y⟩, hy⟩ eq; obtain rfl : j = k := congrArg Prod.fst eq
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq ((emb hx).injective (congrArg Prod.snd eq))))
    refine (mk_le_of_injective hinj).trans ?_; simp only [mk_prod, Cardinal.lift_id, lmk, mk_out]
    exact (mul_le_mul' (a1n i) (beth_le_beth.2 (by rw [nxv]; exact Order.le_succ _))).trans (mul_eq_self (aleph0_le_beth _)).le
  rw [mk_set]
  calc (2 : Cardinal) ^ #(Pf i) ≤ 2 ^ ℶ_ (nx i).toOrd.val := power_le_power_left two_ne_zero hpref
    _ = ℶ_ (nx (nx i)).toOrd.val := by rw [nxv (nx i), beth_succ]
    _ ≤ _ := ble _

private abbrev Arc := {p : Set Dm × Set Dm // p.1 ≠ p.2}
private noncomputable def pc (x y : Set Dm) (h : x ≠ y) : Dm := Classical.choose (Classical.not_forall.1 (Set.ext_iff.not.1 h))
private noncomputable def lb (e : Arc) : Lv := (pc e.1.1 e.1.2 e.2).1

private noncomputable def G0 : SimpleGraph Arc where
  Adj e f := (e.1.2 = f.1.1 ∨ f.1.2 = e.1.1) ∧ lb e ≠ lb f
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private lemma chr : G0.chromaticCardinal = ℵ₁ := by
  let proper : G0.Coloring Lv := Coloring.mk lb fun h => h.2
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨Lv, lmk, ⟨proper⟩⟩) (le_csInf ⟨_, Lv, rfl, ⟨proper⟩⟩ ?_)
  rintro _ ⟨C, rfl, ⟨c0⟩⟩; by_contra! h
  have hC : #C ≤ ℵ₀ := by simpa [aleph_one_le_iff] using not_le.2 h
  obtain ⟨g⟩ := (le_def C ℕ).1 (by simpa using hC)
  let c : G0.Coloring ℕ := Coloring.mk (g ∘ c0) fun h he => c0.valid h (g.injective he)
  let pat (x : Set Dm) := {n : ℕ | ∃ e : Arc, e.1.2 = x ∧ c e = n}
  let chosen (x : Set Dm) (n : ℕ) : Lv := if h : n ∈ pat x then lb (Classical.choose h) else L0
  have hbd (x : Set Dm) : ∃ b : Lv, ∀ n, chosen x n ≤ b :=
    ⟨Ordinal.ToType.mk ⟨⨆ n, (chosen x n).toOrd.val, iSup_lt_omega_one fun n => (chosen x n).toOrd.property⟩, fun n => by
      apply Ordinal.ToType.mk.symm.le_iff_le.1; rw [OrderIso.symm_apply_apply]; exact le_ciSup Ordinal.bddAbove_of_small n⟩
  choose cut hcut using hbd
  obtain ⟨e, he, hh⟩ : ∃ e : Arc, pat e.1.1 = pat e.1.2 ∧ cut e.1.1 < lb e := by
    by_contra! no
    let enc (i : Lv) : Set (Pf i) ↪ Dm := Classical.choice ((le_def _ _).1 (psl i))
    have hinj : Function.Injective (fun x : Set Dm => (pat x, cut x, enc (cut x) (Subtype.val ⁻¹' x))) := fun x y eq => by
      by_contra ne
      have hp : pat x = pat y := congrArg Prod.fst eq; have hc : cut x = cut y := congrArg (Prod.fst ∘ Prod.snd) eq
      have codes : enc (cut x) (Subtype.val ⁻¹' x) = enc (cut y) (Subtype.val ⁻¹' y) := congrArg (Prod.snd ∘ Prod.snd) eq
      rw [← hc] at codes; exact Classical.choose_spec (Classical.not_forall.1 (Set.ext_iff.not.1 ne)) (Set.ext_iff.1 ((enc (cut x)).injective codes) ⟨pc x y ne, no ⟨(x, y), ne⟩ hp⟩)
    have hD : ℵ₁ ≤ #Dm := (a1n L0).trans (ble _)
    have hN : #(Set ℕ) ≤ #Dm := by
      rw [mk_set, mk_nat]; exact ((beth_one.symm.le.trans (beth_le_beth.2 (show 1 ≤ (nx L0).toOrd.val by rw [nxv]; simp))) : 𝔠 ≤ _).trans (ble (nx L0))
    have hinf : ℵ₀ ≤ #Dm := aleph0_lt_aleph_one.le.trans hD
    apply (cantor #Dm).not_ge; rw [← mk_set]; refine (mk_le_of_injective hinj).trans ?_; simp only [mk_prod, Cardinal.lift_id, lmk]
    calc #(Set ℕ) * (ℵ₁ * #Dm) ≤ #Dm * (#Dm * #Dm) := by gcongr
      _ = #Dm := by rw [mul_eq_self hinf, mul_eq_self hinf]
  have hn : c e ∈ pat e.1.1 := he ▸ ⟨e, rfl, rfl⟩; let a := Classical.choose hn; have ha : a.1.2 = e.1.1 ∧ c a = c e := Classical.choose_spec hn
  have hlab : lb a = lb e := by_contra fun h => c.valid ⟨.inl ha.1, h⟩ ha.2
  have hl := hcut e.1.1 (c e); rw [show chosen e.1.1 (c e) = lb a by simp [chosen, hn, a], hlab] at hl; exact hh.not_ge hl

private lemma del (S : Set Arc) [Fintype S] : Erdos111.bipartiteDistance (G0.induce S) ≤ Fintype.card S * ((Fintype.card S).sqrt + 1) := by
  let n := Fintype.card S; let t := n.sqrt + 1; let head (a : S) := a.1.1.2; let tail (a : S) := a.1.1.1
  let inc (x : Set Dm) := Finset.univ.filter (head · = x); let L := (Finset.univ.image head).filter fun x => t ≤ (inc x).card
  have heavy (x : Set Dm) : x ∈ L ↔ t ≤ (inc x).card :=
    ⟨fun hx => (mem_filter.1 hx).2, fun hx => mem_filter.2 ⟨by obtain ⟨a, ha⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) hx); exact mem_image.2 ⟨a, mem_univ _, (mem_filter.1 ha).2⟩, hx⟩⟩
  have hLt : L.card ≤ t := by
    have hsum : L.card * t ≤ n := calc
      L.card * t = ∑ _ ∈ L, t := by simp
      _ ≤ ∑ x ∈ L, (inc x).card := sum_le_sum fun x hx => (heavy x).1 hx
      _ = (univ.filter fun a : S => head a ∈ L).card := sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ n := by simpa [n] using card_filter_le univ (fun a : S => head a ∈ L)
    have hsq : n < t * t := Nat.sqrt_lt.1 (Nat.lt_succ_self n.sqrt)
    by_contra! h; exact hsq.not_ge ((Nat.mul_le_mul_right t h.le).trans hsum)
  let color (a : S) : Fin 2 := if tail a ∈ L then 1 else 0
  let bad (b : S) := univ.filter fun a : S => head a = tail b ∧ color a = color b
  have bad_le (b : S) : (bad b).card ≤ t := by
    by_cases hb : tail b ∈ L
    · exact (card_le_card_of_injOn tail (t := L) (fun a ha => by simpa [color, hb] using (mem_filter.1 ha).2.2)
        (fun a ha d hd eq => Subtype.ext <| Subtype.ext <| Prod.ext eq ((mem_filter.1 ha).2.1.trans (mem_filter.1 hd).2.1.symm))).trans hLt
    · exact (Finset.card_le_card (show bad b ⊆ inc (tail b) from fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2.1⟩)).trans (lt_of_not_ge fun hc => hb ((heavy _).2 hc)).le
  let G := G0.induce S
  let H : SimpleGraph S := { Adj := fun a b => G.Adj a b ∧ color a ≠ color b, symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩, loopless := ⟨fun _ h => h.2 rfl⟩ }
  let U := univ.biUnion fun b : S => (bad b).image fun a => s(a, b)
  have contains : G.edgeSet \ H.edgeSet ⊆ (U : Set (Sym2 S)) := fun p => by
    induction p using Sym2.inductionOn with | _ a b =>
      rintro ⟨hg, hh⟩; have hc : color a = color b := by_contra fun h => hh ⟨hg, h⟩
      rcases (show G0.Adj a.1 b.1 from hg).1 with hd | hd
      · exact mem_biUnion.2 ⟨b, mem_univ _, mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ _, hd, hc⟩, rfl⟩⟩
      · exact mem_biUnion.2 ⟨a, mem_univ _, mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, hd, hc.symm⟩, Sym2.eq_swap⟩⟩
  have hcnt : (G.edgeSet \ H.edgeSet).ncard ≤ n * t := calc
    _ ≤ (U : Set (Sym2 S)).ncard := ncard_le_ncard contains
    _ = U.card := ncard_coe_finset _
    _ ≤ ∑ b : S, ((bad b).image fun a => s(a, b)).card := card_biUnion_le
    _ ≤ ∑ _ : S, t := sum_le_sum fun b _ => card_image_le.trans (bad_le b)
    _ = n * t := by simp [n]
  exact le_trans (Nat.sInf_le (show (G.edgeSet \ H.edgeSet).ncard ∈ _ from ⟨H, fun _ _ h => h.1, ⟨Coloring.mk color fun h => h.2⟩, rfl⟩)) hcnt

theorem OMA.solution : type_of% @Erdos111.erdos_111.variants.upper_bound_existence := ⟨Arc, G0, chr, Asymptotics.IsBigO.of_bound 2 <| by
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hr : (n.sqrt : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbd : Erdos111.hG G0 n ≤ n * (n.sqrt + 1) := csSup_le' fun k ⟨S, hS, hk⟩ => by
    let : Fintype S := (finite_of_ncard_pos (show 0 < S.ncard by omega)).fintype
    simpa [fintypeCard_eq_ncard, hS, hk] using del S
  calc (Erdos111.hG G0 n : ℝ) ≤ n * ((n.sqrt : ℝ) + 1) := by exact_mod_cast hbd
    _ ≤ n * (Real.sqrt n + Real.sqrt n) := by gcongr
    _ = 2 * (n * Real.sqrt n) := by ring
    _ = 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]⟩

end
