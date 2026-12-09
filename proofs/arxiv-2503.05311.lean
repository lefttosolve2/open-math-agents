import OMAStatements.S_arxiv_2503_05311
import Mathlib

namespace OMA.Aux250305311
open Filter Topology OMA.S_arxiv_2503_05311

def HK (k : ℕ) : SimpleGraph (Fin (k+2)) where
  Adj a b := (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)
  symm := ⟨fun a b h => h.symm⟩
  loopless := ⟨fun a h => by omega⟩

def lf {k : ℕ} (i : Fin k) : Fin (k+2) := ⟨i.val + 2, by omega⟩
def c0 {k : ℕ} : Fin (k+2) := ⟨0, by omega⟩
def c1 {k : ℕ} : Fin (k+2) := ⟨1, by omega⟩

theorem lf_inj {k : ℕ} : Function.Injective (lf (k := k)) := by
  intro i j h; have := congrArg Fin.val h; simp only [lf] at this; ext; omega

theorem cases3 {k : ℕ} (a : Fin (k+2)) : a = c0 ∨ a = c1 ∨ ∃ i : Fin k, a = lf i := by
  rcases a with ⟨a, ha⟩
  rcases Nat.lt_or_ge a 2 with h | h
  · interval_cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨⟨a - 2, by omega⟩, by ext; simp only [lf]; omega⟩)

def ed {k : ℕ} : Bool × Fin k → Sym2 (Fin (k+2)) := fun x => s(if x.1 then c0 else c1, lf x.2)

theorem ed_inj {k : ℕ} : Function.Injective (ed (k := k)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  simp only [ed, Sym2.eq_iff] at h
  have e : ∀ (z : Bool) (i : Fin k), (if z then (c0 : Fin (k+2)) else c1) ≠ lf i := by
    intro z i h; have := congrArg Fin.val h; cases z <;> simp [c0, c1, lf] at this
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · have := lf_inj h2
    subst this
    have : x = y := by
      cases x <;> cases y <;> first | rfl | (exfalso; have := congrArg Fin.val h1; simp [c0, c1] at this)
    rw [this]
  · exact absurd h1 (e _ _)

theorem edgeSet_HK (k : ℕ) : (HK k).edgeSet = Set.range (ed (k := k)) := by
  ext e
  induction e with | _ a b => ?_
  rw [SimpleGraph.mem_edgeSet]
  constructor
  · have key : ∀ a b : Fin (k+2), a.val < 2 → 2 ≤ b.val → s(a, b) ∈ Set.range (ed (k := k)) := by
      intro a b ha hb
      rcases cases3 b with rfl | rfl | ⟨i, rfl⟩
      · simp [c0] at hb
      · simp [c1] at hb
      rcases cases3 a with rfl | rfl | ⟨j, rfl⟩
      · exact ⟨(true, i), rfl⟩
      · exact ⟨(false, i), rfl⟩
      · simp [lf] at ha
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact key a b h1 h2
    · rw [Sym2.eq_swap]; exact key b a h1 h2
  · rintro ⟨⟨x, i⟩, h⟩
    rw [← SimpleGraph.mem_edgeSet, ← h]
    change (HK k).Adj _ _
    left
    cases x <;> simp [c0, c1, lf]

theorem edge_ncard (k : ℕ) : (HK k).edgeSet.ncard = 2 * k := by
  rw [edgeSet_HK, ← Set.image_univ, Set.ncard_image_of_injective _ ed_inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp

theorem prod_edges {k : ℕ} [Fintype (HK k).edgeSet] (g : Sym2 (Fin (k+2)) → ℝ) :
    ∏ e ∈ (HK k).edgeFinset, g e = ∏ i : Fin k, (g s(c0, lf i) * g s(c1, lf i)) := by
  classical
  have : (HK k).edgeFinset = Finset.univ.image (ed (k := k)) := by
    ext e; rw [SimpleGraph.mem_edgeFinset, edgeSet_HK]; simp
  rw [this, Finset.prod_image ed_inj.injOn, Fintype.prod_prod_type, Fintype.prod_bool, Finset.prod_mul_distrib]
  simp [ed]

theorem strict (k : ℕ) (hk : 0 < k) : StrictlyBalanced (HK k) := by
  classical
  intro J hJ hne
  rw [edge_ncard]
  let A : Finset Bool := Finset.univ.filter fun x => (if x then (c0 : Fin (k+2)) else c1) ∈ J.verts
  let B : Finset (Fin k) := Finset.univ.filter fun i => lf i ∈ J.verts
  have hA : A.card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have hB : B.card ≤ k := (Finset.card_le_univ _).trans (by simp)
  have hverts : J.verts.ncard = A.card + B.card := by
    let cc : Bool → Fin (k+2) := fun x => if x then c0 else c1
    have hcc : Function.Injective cc := by
      intro x y h
      cases x <;> cases y <;> first | rfl | (exfalso; have := congrArg Fin.val h; simp [cc, c0, c1] at this)
    have : J.verts = ((A.image cc ∪ B.image lf : Finset (Fin (k+2))) : Set (Fin (k+2))) := by
      ext a
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
      constructor
      · intro ha
        rcases cases3 a with rfl | rfl | ⟨i, rfl⟩
        · exact Or.inl ⟨true, by simpa [A] using ha, rfl⟩
        · exact Or.inl ⟨false, by simpa [A] using ha, rfl⟩
        · exact Or.inr ⟨i, by simpa [B] using ha, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact (Finset.mem_filter.1 hx).2
        · exact (Finset.mem_filter.1 hi).2
    rw [this, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hcc,
      Finset.card_image_of_injective _ lf_inj]
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨i, _, h⟩ := Finset.mem_image.1 h2
    have := congrArg Fin.val h
    cases x <;> simp [cc, c0, c1, lf] at this
  have hsub : J.edgeSet ⊆ ((A ×ˢ B).image ed : Finset (Sym2 (Fin (k+2)))) := by
    intro e he
    have h1 := J.edgeSet_subset he
    rw [edgeSet_HK] at h1
    obtain ⟨⟨x, i⟩, rfl⟩ := h1
    have hadj : J.Adj (if x then c0 else c1) (lf i) := he
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨(x, i), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, J.edge_vert hadj⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, J.edge_vert hadj.symm⟩
  have hle : J.edgeSet.ncard ≤ A.card * B.card := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by rw [Finset.card_product])
  have hpos : 0 < A.card + B.card := by
    rw [← hverts]; exact (Set.ncard_pos (Set.toFinite _)).2 hne
  have hlt : A.card = 2 → B.card = k → J.edgeSet.ncard < 2 * k := by
    intro h2 hk
    rw [← edge_ncard k]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine lt_of_le_of_ne J.edgeSet_subset fun heq => ?_
    apply hJ.ne
    have hv : J.verts = Set.univ := by
      rw [Set.eq_univ_iff_ncard, hverts, h2, hk]; simp [add_comm]
    apply SimpleGraph.Subgraph.ext
    · rw [hv]; rfl
    · ext a b
      rw [← SimpleGraph.Subgraph.mem_edgeSet, heq]; rfl
  rw [hverts]
  generalize J.edgeSet.ncard = e at *
  generalize A.card = a at *
  generalize B.card = b at *
  interval_cases a
  · have : e = 0 := by omega
    subst this
    have : 0 < b := by omega
    simp only [zero_mul, zero_add]; positivity
  · nlinarith
  · rcases hB.lt_or_eq with h | h
    · nlinarith
    · have := hlt rfl h
      subst h; nlinarith

theorem frac (k : ℕ) (hk : 2 ≤ k) : 1 < fractionalIndependence (HK k) := by
  have hmem : (k : ℝ) ≤ fractionalIndependence (HK k) := by
    apply le_csSup
    · refine ⟨(k+2 : ℕ), ?_⟩
      rintro a ⟨x, hx, _, rfl⟩
      calc ∑ i, x i ≤ ∑ i : Fin (k+2), (1:ℝ) := Finset.sum_le_sum fun i _ => (hx i).2
        _ = _ := by simp
    · refine ⟨fun a => if a.val < 2 then 0 else 1, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> simp
      · intro i j hij
        rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only <;> split_ifs <;> first | omega | norm_num
      · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem maxdeg (k : ℕ) [DecidableRel (HK k).Adj] : k ≤ (HK k).maxDegree := by
  refine le_trans ?_ ((HK k).degree_le_maxDegree c0)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (Finset.univ.image (lf (k := k))) ⊆ (HK k).neighborFinset c0 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    rw [SimpleGraph.mem_neighborFinset]
    left; simp [c0, lf]
  have h := Finset.card_le_card this
  rwa [Finset.card_image_of_injective _ lf_inj, Finset.card_univ, Fintype.card_fin] at h

noncomputable def pp (n : ℕ) : ℝ := 1 / Real.sqrt ((n:ℝ) + 2)

theorem pp_sq (n : ℕ) : pp n ^ 2 = 1 / ((n:ℝ)+2) := by
  rw [pp, div_pow, Real.sq_sqrt (by positivity), one_pow]

theorem pp_pos (n : ℕ) : 0 < pp n := by unfold pp; positivity

theorem pp_lt (n : ℕ) : pp n < 1 := by
  have h := pp_sq n
  have h2 : pp n ^2 < 1 := by
    rw [h, div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  nlinarith [pp_pos n]

theorem tend1 (d : ℕ) (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ => pp n / (n : ℝ)^(-(1 : ℝ) / d)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/6:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
  · have := pp_pos n; positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    have h1 : pp n ≤ (n:ℝ)^(-(1/2:ℝ)) := by
      unfold pp
      rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, one_div]
      gcongr; linarith
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (n:ℝ)^(-(1/3:ℝ)) ≤ (n:ℝ)^(-(1:ℝ)/d) := by
      apply Real.rpow_le_rpow_of_exponent_le hn1
      rw [neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by norm_num) hd'
    have hpos : 0 < (n:ℝ)^(-(1/3:ℝ)) := by positivity
    calc pp n / (n:ℝ)^(-(1:ℝ)/d) ≤ (n:ℝ)^(-(1/2:ℝ)) / (n:ℝ)^(-(1/3:ℝ)) :=
          div_le_div₀ (by positivity) h1 hpos h2
      _ = _ := by rw [← Real.rpow_sub hn0]; norm_num

theorem tend2 (k : ℕ) (β : ℝ) :
    Tendsto (fun n : ℕ => (Real.log n)^β / ((n : ℝ)^(k+2) * pp n ^ (2*k))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ β / x ^ (1:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop β one_pos).tendsto_div_nhds_zero
  have h1 := (h0.comp tendsto_natCast_atTop_atTop).const_mul ((3:ℝ)^k)
  rw [mul_zero] at h1
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have := pp_pos n
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log n ^ β := Real.rpow_nonneg (Real.log_natCast_nonneg n) _
    simp only [Function.comp, Real.rpow_one]
    rw [← mul_div_assoc, mul_comm ((3:ℝ)^k), mul_div_assoc]
    have e : (n:ℝ)^(k+2) * pp n^(2*k) = (n:ℝ)^2 * ((n:ℝ)/(n+2))^k := by
      rw [pow_mul, pp_sq, pow_add, div_pow, div_pow, one_pow]; field_simp
    have h3 : (1/3:ℝ)^k ≤ ((n:ℝ)/(n+2))^k := by
      apply pow_le_pow_left₀ (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    rw [e, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hl
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
    calc (n:ℝ)/3^k = n * (1/3)^k := by rw [div_pow, one_pow]; ring
      _ ≤ (n:ℝ)^2 * ((n:ℝ)/(n+2))^k := by
        apply mul_le_mul _ h3 (by positivity) (by positivity); nlinarith

/-! ### probability lower bound -/

/-- weighted sum over subsets of `E` -/
noncomputable def PS {α : Type} [DecidableEq α] (p : ℝ) (E : Finset α) (φ : Finset α → ℝ) : ℝ :=
  ∑ s ∈ E.powerset, p^s.card * (1-p)^(E.card - s.card) * φ s

theorem PS_insert {α : Type} [DecidableEq α] (p : ℝ) (E : Finset α) (a : α) (ha : a ∉ E) (φ : Finset α → ℝ) :
    PS p (insert a E) φ = (1-p) * PS p E φ + p * PS p E (fun s => φ (insert a s)) := by
  unfold PS
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hc := Finset.card_le_card (Finset.mem_powerset.1 hs)
    rw [Finset.card_insert_of_notMem ha, show E.card + 1 - s.card = (E.card - s.card) + 1 by omega]
    ring
  · refine Finset.sum_congr rfl fun s hs => ?_
    have has : a ∉ s := fun h => ha (Finset.mem_powerset.1 hs h)
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem has,
      show E.card + 1 - (s.card + 1) = E.card - s.card by omega]
    ring

theorem PS_congr {α : Type} [DecidableEq α] (p : ℝ) (E : Finset α) {φ ψ : Finset α → ℝ}
    (h : ∀ s ⊆ E, φ s = ψ s) : PS p E φ = PS p E ψ :=
  Finset.sum_congr rfl fun s hs => by rw [h s (Finset.mem_powerset.1 hs)]

theorem PS_mul {α : Type} [DecidableEq α] (p c : ℝ) (E : Finset α) (φ : Finset α → ℝ) :
    PS p E (fun s => φ s * c) = PS p E φ * c := by
  unfold PS; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring

theorem PS_one {α : Type} [DecidableEq α] (p : ℝ) (E : Finset α) : PS p E (fun _ => 1) = 1 := by
  induction E using Finset.induction_on with
  | empty => simp [PS]
  | insert a E ha ih => rw [PS_insert p E a ha, ih]; ring

theorem PS_prod {α β : Type} [DecidableEq α] [DecidableEq β] (p : ℝ) (E0 : Finset α) (a b : β → α) (U : Finset β) (V : Finset β)
    (ha : ∀ u ∈ V, a u ∉ E0) (hb : ∀ u ∈ V, b u ∉ E0)
    (haa : ∀ u ∈ V, ∀ w ∈ V, a u = a w → u = w) (hbb : ∀ u ∈ V, ∀ w ∈ V, b u = b w → u = w)
    (hab : ∀ u ∈ V, ∀ w ∈ V, a u ≠ b w) :
    PS p (E0 ∪ V.image a ∪ V.image b) (fun s => if ∀ u ∈ V, (a u ∈ s ∧ b u ∈ s) ↔ u ∈ U then 1 else 0)
      = ∏ u ∈ V, (if u ∈ U then p^2 else 1 - p^2) := by
  induction V using Finset.induction_on with
  | empty => simp [PS_one]
  | insert v V hv ih =>
    have hm : ∀ u ∈ V, u ∈ insert v V := fun u hu => Finset.mem_insert_of_mem hu
    have hv' := Finset.mem_insert_self v V
    have ih := ih (fun u hu => ha u (hm u hu)) (fun u hu => hb u (hm u hu))
      (fun u hu w hw => haa u (hm u hu) w (hm w hw)) (fun u hu w hw => hbb u (hm u hu) w (hm w hw))
      (fun u hu w hw => hab u (hm u hu) w (hm w hw))
    set E := E0 ∪ V.image a ∪ V.image b with hE
    have hne : ∀ u ∈ V, u ≠ v := fun u hu h => hv (h ▸ hu)
    have hbE : b v ∉ E := by
      simp only [hE, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨⟨hb v hv', fun u hu h => hab u (hm u hu) v hv' h⟩,
        fun u hu h => hne u hu (hbb u (hm u hu) v hv' h)⟩
    have haE : a v ∉ insert (b v) E := by
      simp only [hE, Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨hab v hv' v hv', ⟨ha v hv', fun u hu h => hne u hu (haa u (hm u hu) v hv' h)⟩,
        fun u hu h => hab v hv' u (hm u hu) h.symm⟩
    have haE' : a v ∉ E := fun h => haE (Finset.mem_insert_of_mem h)
    have hEE : E0 ∪ (insert v V).image a ∪ (insert v V).image b = insert (a v) (insert (b v) E) := by
      ext x; simp only [hE, Finset.image_insert, Finset.mem_union, Finset.mem_insert]; tauto
    have hmem : ∀ (s : Finset α) u, u ∈ V → ((a u ∈ insert (a v) s ↔ a u ∈ s) ∧ (a u ∈ insert (b v) s ↔ a u ∈ s)
        ∧ (b u ∈ insert (a v) s ↔ b u ∈ s) ∧ (b u ∈ insert (b v) s ↔ b u ∈ s)) := by
      intro s u hu
      have h1 : a u ≠ a v := fun h => hne u hu (haa u (hm u hu) v hv' h)
      have h2 : a u ≠ b v := hab u (hm u hu) v hv'
      have h3 : b u ≠ a v := fun h => hab v hv' u (hm u hu) h.symm
      have h4 : b u ≠ b v := fun h => hne u hu (hbb u (hm u hu) v hv' h)
      simp [Finset.mem_insert, h1, h2, h3, h4]
    let φ : Finset α → ℝ := fun s => if ∀ u ∈ V, (a u ∈ s ∧ b u ∈ s) ↔ u ∈ U then 1 else 0
    let x : ℝ := if v ∈ U then 0 else 1
    let y : ℝ := if v ∈ U then 1 else 0
    have hgen : ∀ (s : Finset α) (Φ : Prop) [Decidable Φ], ((a v ∈ s ∧ b v ∈ s) ↔ Φ) →
        (if ∀ u ∈ insert v V, (a u ∈ s ∧ b u ∈ s) ↔ u ∈ U then (1:ℝ) else 0)
          = φ s * (if (Φ ↔ v ∈ U) then 1 else 0) := by
      intro s Φ _ h
      simp only [Finset.forall_mem_insert, h, φ]
      by_cases h1 : (Φ ↔ v ∈ U) <;> simp [h1]
    have hcong : ∀ (s s' : Finset α), (∀ u ∈ V, (a u ∈ s ↔ a u ∈ s') ∧ (b u ∈ s ↔ b u ∈ s')) → φ s = φ s' := by
      intro s s' h
      simp only [φ]
      congr 1
      apply propext
      exact forall₂_congr fun u hu => by rw [(h u hu).1, (h u hu).2]
    rw [hEE, PS_insert _ _ _ haE, PS_insert _ _ _ hbE, PS_insert _ _ _ hbE]
    have e1 : PS p E (fun s => if ∀ u ∈ insert v V, (a u ∈ s ∧ b u ∈ s) ↔ u ∈ U then (1:ℝ) else 0)
        = PS p E φ * x := by
      rw [← PS_mul]
      apply PS_congr
      intro s hs
      have hn : a v ∉ s := fun h => haE' (hs h)
      have hh := hgen s False (by simp [hn])
      rw [hh]; simp [x]
    have e2 : PS p E (fun s => if ∀ u ∈ insert v V, (a u ∈ insert (b v) s ∧ b u ∈ insert (b v) s) ↔ u ∈ U then (1:ℝ) else 0)
        = PS p E φ * x := by
      rw [← PS_mul]
      apply PS_congr
      intro s hs
      have hn : a v ∉ insert (b v) s := fun h => haE (Finset.insert_subset_insert _ hs h)
      have hh := hgen (insert (b v) s) False (by simp [hn])
      rw [hh, hcong _ s fun u hu => ⟨(hmem s u hu).2.1, (hmem s u hu).2.2.2⟩]; simp [x]
    have e3 : PS p E (fun s => if ∀ u ∈ insert v V, (a u ∈ insert (a v) s ∧ b u ∈ insert (a v) s) ↔ u ∈ U then (1:ℝ) else 0)
        = PS p E φ * x := by
      rw [← PS_mul]
      apply PS_congr
      intro s hs
      have hn : b v ∉ insert (a v) s := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hab v hv' v hv' h.symm, fun h => hbE (hs h)⟩
      have hh := hgen (insert (a v) s) False (by simp [hn])
      rw [hh, hcong _ s fun u hu => ⟨(hmem s u hu).1, (hmem s u hu).2.2.1⟩]; simp [x]
    have e4 : PS p E (fun s => if ∀ u ∈ insert v V, (a u ∈ insert (a v) (insert (b v) s) ∧
        b u ∈ insert (a v) (insert (b v) s)) ↔ u ∈ U then (1:ℝ) else 0) = PS p E φ * y := by
      rw [← PS_mul]
      apply PS_congr
      intro s hs
      have hh := hgen (insert (a v) (insert (b v) s)) True (by simp)
      rw [hh, hcong _ s fun u hu => ⟨(hmem _ u hu).1.trans (hmem s u hu).2.1,
        (hmem _ u hu).2.2.1.trans (hmem s u hu).2.2.2⟩]; simp [y]
    rw [e1, e2, e3, e4, Finset.prod_insert hv]
    change _ = _ * _
    rw [← ih]
    by_cases hvU : v ∈ U <;> simp only [x, y, hvU, if_true, if_false] <;> simp only [φ] <;> ring


def fm {k N : ℕ} (g : Fin k → Fin N) (a : Fin (k+2)) : Fin (N+2) :=
  if h0 : a.val < 2 then ⟨a.val, by omega⟩ else lf (g ⟨a.val - 2, by omega⟩)

theorem fm0 {k N : ℕ} (g : Fin k → Fin N) : fm g c0 = c0 := by
  unfold fm; rw [dif_pos (by simp [c0])]; ext; simp [c0]

theorem fm1 {k N : ℕ} (g : Fin k → Fin N) : fm g c1 = c1 := by
  unfold fm; rw [dif_pos (by simp [c1])]; ext; simp [c1]

theorem fm2 {k N : ℕ} (g : Fin k → Fin N) (i : Fin k) : fm g (lf i) = lf (g i) := by
  unfold fm; rw [dif_neg (by simp [lf])]; congr 2

theorem fm_inj {k N : ℕ} (g : Fin k → Fin N) (hg : Function.Injective g) : Function.Injective (fm g) := by
  intro a b hab
  have e : ∀ i : Fin N, (c0 : Fin (N+2)) ≠ lf i := fun i h => by
    have := congrArg Fin.val h; simp [c0, lf] at this
  have e' : ∀ i : Fin N, (c1 : Fin (N+2)) ≠ lf i := fun i h => by
    have := congrArg Fin.val h; simp [c1, lf] at this
  have e2 : (c0 : Fin (N+2)) ≠ c1 := fun h => by
    have := congrArg Fin.val h; simp [c1, c0] at this
  rcases cases3 a with rfl | rfl | ⟨i, rfl⟩ <;> rcases cases3 b with rfl | rfl | ⟨l, rfl⟩ <;>
    simp only [fm0, fm1, fm2] at hab
  · rfl
  · exact absurd hab e2
  · exact absurd hab (e _)
  · exact absurd hab.symm e2
  · rfl
  · exact absurd hab (e' _)
  · exact absurd hab.symm (e _)
  · exact absurd hab.symm (e' _)
  · rw [hg (lf_inj hab)]

theorem fm_adj {k N : ℕ} (G : SimpleGraph (Fin (N+2))) (g : Fin k → Fin N)
    (h : ∀ i, G.Adj c0 (lf (g i)) ∧ G.Adj c1 (lf (g i))) (a b : Fin (k+2)) (ha : a.val < 2) (hb : 2 ≤ b.val) :
    G.Adj (fm g a) (fm g b) := by
  rcases cases3 b with rfl | rfl | ⟨i, rfl⟩
  · simp [c0] at hb
  · simp [c1] at hb
  rw [fm2]
  rcases cases3 a with rfl | rfl | ⟨l, rfl⟩
  · rw [fm0]; exact (h i).1
  · rw [fm1]; exact (h i).2
  · simp [lf] at ha

def fcopy {k N : ℕ} (G : SimpleGraph (Fin (N+2))) (g : Fin k → Fin N) (hg : Function.Injective g)
    (h : ∀ i, G.Adj c0 (lf (g i)) ∧ G.Adj c1 (lf (g i))) : SimpleGraph.Copy (HK k) G where
  toHom := ⟨fm g, fun {a b} (hab : (HK k).Adj a b) => hab.elim (fun h1 => fm_adj G g h a b h1.1 h1.2)
    (fun h1 => (fm_adj G g h b a h1.1 h1.2).symm)⟩
  injective' := fm_inj g hg

theorem lcc {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.labelledCopyCount H = Nat.card (SimpleGraph.Copy H G) := by
  classical
  unfold SimpleGraph.labelledCopyCount
  rw [Nat.card_eq_fintype_card]

theorem fcopy_inj {k N : ℕ} (G : SimpleGraph (Fin (N+2))) (U : Finset (Fin N))
    (h : ∀ u ∈ U, G.Adj c0 (lf u) ∧ G.Adj c1 (lf u)) :
    ∃ F : (Fin k ↪ U) → SimpleGraph.Copy (HK k) G, Function.Injective F := by
  refine ⟨fun g => fcopy G (fun i => (g i).1) (fun i l hil => g.injective (Subtype.ext hil))
    (fun i => h _ (g i).2), ?_⟩
  intro g g' hgg
  have h1 : ∀ a, fm (fun i => (g i).1) a = fm (fun i => (g' i).1) a :=
    fun a => congrArg (fun c : SimpleGraph.Copy (HK k) G => c.toHom a) hgg
  apply DFunLike.ext
  intro i
  have h2 := h1 (lf i)
  rw [fm2, fm2] at h2
  exact Subtype.ext (lf_inj h2)

theorem copies_lb {k N D : ℕ} (G : SimpleGraph (Fin (N+2))) (U : Finset (Fin N)) (hU : U.card = D)
    (h : ∀ u ∈ U, G.Adj c0 (lf u) ∧ G.Adj c1 (lf u)) : D.descFactorial k ≤ G.labelledCopyCount (HK k) := by
  have hc : Nat.card (Fin k ↪ U) = D.descFactorial k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_coe, hU, Fintype.card_fin]
  obtain ⟨F, hF⟩ := fcopy_inj (k := k) G U h
  haveI : Finite (SimpleGraph.Copy (HK k) G) := by
    apply Finite.of_injective (fun c : SimpleGraph.Copy (HK k) G => fun a => c.toHom a)
    intro c c' hcc
    cases c; cases c'
    congr 1
    exact DFunLike.ext _ _ fun a => congrFun hcc a
  rw [lcc]
  exact hc.symm.le.trans (Nat.card_le_card_of_injective F hF)

theorem prob_lb {k N D : ℕ} {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hD : (1+δ) * ((N+2 : ℕ) : ℝ)^(k+2) * p^(2*k) ≤ D.descFactorial k) :
    (N.choose D : ℝ) * (p^2)^D * (1-p^2)^(N-D) ≤ upperTail (HK k) (N+2) p δ := by
  classical
  unfold upperTail
  rw [edge_ncard]
  set F : SimpleGraph (Fin (N+2)) → ℝ := fun G =>
    if (1+δ) * ((N+2:ℕ) : ℝ)^(k+2) * p^(2*k) ≤ (G.labelledCopyCount (HK k) : ℝ)
    then p^G.edgeSet.ncard * (1-p)^((N+2).choose 2 - G.edgeSet.ncard) else 0 with hF
  have hp1' : 0 < 1 - p := by linarith
  have hF0 : ∀ G, 0 ≤ F G := by
    intro G; simp only [hF]; split_ifs <;> positivity
  set E : Finset (Sym2 (Fin (N+2))) := (⊤ : SimpleGraph (Fin (N+2))).edgeFinset with hE
  have hEc : E.card = (N+2).choose 2 := by
    rw [hE, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hEd : ∀ s ⊆ E, (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin (N+2))))).edgeSet = s := by
    intro s hs
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have := hs h
      rw [hE, SimpleGraph.mem_edgeFinset] at this
      exact (⊤ : SimpleGraph (Fin (N+2))).not_isDiag_of_mem_edgeSet this
  let a : Fin N → Sym2 (Fin (N+2)) := fun u => s(c0, lf u)
  let b : Fin N → Sym2 (Fin (N+2)) := fun u => s(c1, lf u)
  have ne0 : ∀ u : Fin N, (c0 : Fin (N+2)) ≠ lf u := fun u h => by
    have := congrArg Fin.val h; simp [c0, lf] at this
  have ne1 : ∀ u : Fin N, (c1 : Fin (N+2)) ≠ lf u := fun u h => by
    have := congrArg Fin.val h; simp [c1, lf] at this
  have ha : ∀ u, a u ∈ E := fun u => by
    rw [hE, SimpleGraph.mem_edgeFinset]; exact ne0 u
  have hb : ∀ u, b u ∈ E := fun u => by
    rw [hE, SimpleGraph.mem_edgeFinset]; exact ne1 u
  set E0 : Finset (Sym2 (Fin (N+2))) := E \ (Finset.univ.image a ∪ Finset.univ.image b) with hE0
  have hEE : E0 ∪ Finset.univ.image a ∪ Finset.univ.image b = E := by
    rw [hE0, Finset.union_assoc, Finset.sdiff_union_of_subset]
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h; exact ha u
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h; exact hb u
  have hab : ∀ u w, a u ≠ b w := by
    intro u w h
    have := ed_inj (a₁ := (true, u)) (a₂ := (false, w)) h
    simp at this
  have haa : ∀ u w, a u = a w → u = w := by
    intro u w h
    have := ed_inj (a₁ := (true, u)) (a₂ := (true, w)) h
    simpa using this
  have hbb : ∀ u w, b u = b w → u = w := by
    intro u w h
    have := ed_inj (a₁ := (false, u)) (a₂ := (false, w)) h
    simpa using this
  let Ev : Finset (Fin N) → Finset (Sym2 (Fin (N+2))) → ℝ := fun U s =>
    if ∀ u ∈ (Finset.univ : Finset (Fin N)), (a u ∈ s ∧ b u ∈ s) ↔ u ∈ U then 1 else 0
  have hPS : ∀ U, PS p E (Ev U) = ∏ u : Fin N, (if u ∈ U then p^2 else 1 - p^2) := by
    intro U
    have := PS_prod p E0 a b U Finset.univ
      (fun u _ h => (Finset.mem_sdiff.1 h).2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))))
      (fun u _ h => (Finset.mem_sdiff.1 h).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))))
      (fun u _ w _ => haa u w) (fun u _ w _ => hbb u w) (fun u _ w _ => hab u w)
    rw [hEE] at this
    refine Eq.trans (PS_congr p E fun s _ => ?_) this
    simp only [Ev]
    congr
  have hprod : ∀ U ∈ Finset.powersetCard D (Finset.univ : Finset (Fin N)),
      PS p E (Ev U) = (p^2)^D * (1-p^2)^(N-D) := by
    intro U hU
    have hUc := (Finset.mem_powersetCard.1 hU).2
    rw [hPS, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [← hUc]; congr 1; ext; simp
    · have : (Finset.univ.filter fun u : Fin N => u ∉ U) = Uᶜ := by ext; simp
      rw [this, Finset.card_compl, Fintype.card_fin, hUc]
  calc (N.choose D : ℝ) * (p^2)^D * (1-p^2)^(N-D)
      = ∑ U ∈ Finset.powersetCard D (Finset.univ : Finset (Fin N)), PS p E (Ev U) := by
        rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    _ = ∑ s ∈ E.powerset, p^s.card * (1-p)^(E.card - s.card) *
          ∑ U ∈ Finset.powersetCard D (Finset.univ : Finset (Fin N)), Ev U s := by
        unfold PS
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
    _ ≤ ∑ s ∈ E.powerset, F (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin (N+2))))) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hsE := Finset.mem_powerset.1 hs
        have hed := hEd s hsE
        have hW : 0 ≤ p^s.card * (1-p)^(E.card - s.card) := by positivity
        let U0 : Finset (Fin N) := Finset.univ.filter fun u => a u ∈ s ∧ b u ∈ s
        have hEv : ∀ U, Ev U s = if U = U0 then 1 else 0 := by
          intro U
          simp only [Ev]
          congr 1
          apply propext
          constructor
          · intro h; ext u; simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (h u (Finset.mem_univ u)).symm
          · rintro rfl u _; simp [U0]
        simp_rw [hEv]
        rw [Finset.sum_ite_eq']
        split_ifs with hU
        · have hUc := (Finset.mem_powersetCard.1 hU).2
          have hcop := copies_lb (k := k) (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin (N+2))))) U0 hUc (by
            intro u hu
            have hu := (Finset.mem_filter.1 hu).2
            exact ⟨⟨hu.1, ne0 u⟩, ⟨hu.2, ne1 u⟩⟩)
          simp only [hF]
          rw [if_pos (hD.trans (by exact_mod_cast hcop)), hed, Set.ncard_coe_finset, ← hEc, mul_one]
        · rw [mul_zero]; exact hF0 _
    _ = ∑ G ∈ E.powerset.image (fun s : Finset (Sym2 (Fin (N+2))) => SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin (N+2))))), F G := by
        rw [Finset.sum_image]
        intro s hs t ht hst
        have h1 := hEd s (Finset.mem_powerset.1 hs)
        have h2 := hEd t (Finset.mem_powerset.1 ht)
        have hst : SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin (N+2)))) = SimpleGraph.fromEdgeSet (t : Set (Sym2 (Fin (N+2)))) := hst
        rw [hst, h2] at h1
        exact_mod_cast h1.symm
    _ ≤ ∑ G, F G := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun G _ _ => hF0 G

theorem prob_num {N D : ℕ} (hD : 1 ≤ D) (hN : 2 * D + 4 ≤ N) :
    Real.exp (-2) * (1/(2*(D:ℝ)))^D ≤ (N.choose D : ℝ) * (pp (N+2)^2)^D * (1-pp (N+2)^2)^(N-D) := by
  rw [pp_sq]
  push_cast
  set x : ℝ := 1/((N:ℝ)+2+2)
  have hN' : (4:ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1/2 := by
    simp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1 : Real.exp (-2) ≤ (1-x)^(N-D) := by
    have e1 : Real.exp (-2*x) ≤ 1 - x := by
      have h := Real.add_one_le_exp (2*x)
      have h2 : 1 ≤ (1-x) * Real.exp (2*x) := by nlinarith
      rw [show -2*x = -(2*x) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact h2
    calc Real.exp (-2) ≤ Real.exp (-2*x)^(N-D) := by
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.2
          have hc : ((N-D:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N D
          have : x * ((N:ℝ)+2+2) = 1 := by simp only [x]; field_simp
          nlinarith
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le e1 _
  have h2 : (1/(2*(D:ℝ)))^D ≤ (N.choose D : ℝ) * x^D := by
    have hc : (((N+1-D:ℕ):ℝ)^D) / (D.factorial : ℝ) ≤ N.choose D := Nat.pow_le_choose D N
    have hf : (D.factorial : ℝ) ≤ (D:ℝ)^D := by exact_mod_cast Nat.factorial_le_pow D
    have hD0 : (0:ℝ) < D := by exact_mod_cast hD
    have hfpos : (0:ℝ) < D.factorial := by exact_mod_cast D.factorial_pos
    have h3 : (1/(2*(D:ℝ)))^D ≤ ((N+1-D:ℕ):ℝ)^D / (D:ℝ)^D * x^D := by
      rw [← div_pow, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have h4 : ((N:ℝ)+4)/2 ≤ ((N+1-D:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        have : 2*(D:ℝ)+4 ≤ N := by exact_mod_cast hN
        linarith
      simp only [x]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine h3.trans ?_
    gcongr
    refine le_trans ?_ hc
    gcongr
  calc _ = (1/(2*(D:ℝ)))^D * Real.exp (-2) := by ring
    _ ≤ _ := mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)

theorem neglog {k N D : ℕ} {δ : ℝ} (hD1 : 1 ≤ D) (hN : 2 * D + 4 ≤ N)
    (hD : (1+δ) * ((N+2 : ℕ) : ℝ)^(k+2) * pp (N+2)^(2*k) ≤ D.descFactorial k) :
    -Real.log (upperTail (HK k) (N+2) (pp (N+2)) δ) ≤ D * Real.log (2*D) + 2 := by
  have h := (prob_num hD1 hN).trans (prob_lb (pp_pos _) (pp_lt _) hD)
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD1
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow, one_div, Real.log_inv] at hl
  linarith

/-! ### mean-field lower bound -/

theorem yz {y z : ℝ} (hy : 0 ≤ y) (hz : 0 < z) : y - z ≤ y * Real.log (y/z) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp; exact hz.le
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hz)
  rw [inv_div] at h
  have := mul_le_mul_of_nonneg_left h hy.le
  have e : y * (1 - z/y) = y - z := by field_simp
  linarith

noncomputable def JJ (p x : ℝ) : ℝ := x * Real.log (x/p) - x + p

theorem JJ_nn {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : 0 ≤ JJ p x := by
  have := yz hx hp; unfold JJ; linarith

theorem ent_ge {p x : ℝ} (hp1 : p < 1) (hx : x ≤ 1) : JJ p x ≤ entropyCost p x := by
  have := yz (y := 1 - x) (z := 1 - p) (by linarith) (by linarith)
  unfold JJ entropyCost; linarith

theorem JB {p x τ ℓ : ℝ} (hp : 0 < p) (hτ : 0 < τ) (hℓ : ℓ + 1 ≤ Real.log (τ/p)) (hx : τ < x) :
    x * ℓ ≤ JJ p x := by
  have h : Real.log (τ/p) ≤ Real.log (x/p) := Real.log_le_log (by positivity) (by gcongr)
  have hx0 : 0 < x := hτ.trans hx
  have := mul_le_mul_of_nonneg_left (hℓ.trans h) hx0.le
  unfold JJ; linarith

theorem JA {p x τ : ℝ} (hp : 0 < p) (hx0 : 0 ≤ x) (hx : x ≤ τ) : x^2 ≤ 81 * p^2 + τ * JJ p x := by
  have hJ := JJ_nn hp hx0
  have hτ : 0 ≤ τ := hx0.trans hx
  rcases le_or_gt x (9*p) with h | h
  · have : x^2 ≤ (9*p)^2 := pow_le_pow_left₀ hx0 h 2
    nlinarith [mul_nonneg hτ hJ]
  · have hl : 2 ≤ Real.log (x/p) := by
      rw [Real.le_log_iff_exp_le (div_pos (by linarith) hp), le_div_iff₀ hp]
      have he : Real.exp 2 ≤ 9 := by
        have := Real.exp_one_lt_d9
        have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [e]; nlinarith [Real.exp_pos 1]
      nlinarith
    have hJx : x ≤ JJ p x := by
      have := mul_le_mul_of_nonneg_left hl hx0
      unfold JJ; linarith
    nlinarith [mul_le_mul hx hJx hx0 hτ, sq_nonneg p]

theorem sum_edges {n : ℕ} (h : Sym2 (Fin n) → ℝ) (h0 : ∀ e, 0 ≤ h e) :
    ∑ x : Fin n, ∑ u : Fin n, (if x = u then 0 else h s(x,u)) ≤
      2 * ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, h e := by
  classical
  have e1 : ∀ x u : Fin n, (if x = u then 0 else h s(x,u)) =
      (if x < u then h s(x,u) else 0) + (if u < x then h s(x,u) else 0) := by
    intro x u
    rcases lt_trichotomy x u with hh | hh | hh
    · rw [if_neg hh.ne, if_pos hh, if_neg hh.not_gt, add_zero]
    · subst hh; simp
    · rw [if_neg hh.ne', if_neg hh.not_gt, if_pos hh, zero_add]
  simp_rw [e1, Finset.sum_add_distrib]
  have e2 : ∑ x : Fin n, ∑ u : Fin n, (if u < x then h s(x,u) else 0) =
      ∑ x : Fin n, ∑ u : Fin n, (if x < u then h s(x,u) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
    rw [Sym2.eq_swap]
  rw [e2, ← two_mul]
  gcongr
  rw [← Finset.sum_product', ← Finset.sum_filter]
  rw [← Finset.sum_image (f := h) (g := fun x : Fin n × Fin n => s(x.1, x.2))]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
      rw [SimpleGraph.mem_edgeFinset]
      exact (Finset.mem_filter.1 hx).2.ne
    · exact fun e _ _ => h0 e
  · rintro ⟨x, u⟩ hx ⟨y, w⟩ hy hxy
    have hx := (Finset.mem_filter.1 hx).2
    have hy := (Finset.mem_filter.1 hy).2
    simp only [Sym2.eq_iff] at hxy hx hy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hx hy.not_gt

theorem wc_le {k n : ℕ} (q : Sym2 (Fin n) → ℝ) (hq : ∀ e, 0 ≤ q e) (Q : Fin n → Fin n → ℝ)
    (hQ : ∀ x u, Q x u = if x = u then 0 else q s(x,u)) :
    weightedCopies (HK k) q ≤ ∑ x, ∑ y, (∑ u, Q x u * Q y u)^k := by
  classical
  have hQ0 : ∀ x u, 0 ≤ Q x u := fun x u => by rw [hQ]; split_ifs; exacts [le_rfl, hq _]
  unfold weightedCopies
  simp_rw [prod_edges, Sym2.map_mk]
  simp_rw [Fintype.sum_pow]
  rw [← Finset.sum_product']
  have e2 : ∑ x ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
      ∑ g : Fin k → Fin n, ∏ i, Q x.1 (g i) * Q x.2 (g i) =
      ∑ z ∈ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))) ×ˢ (Finset.univ : Finset (Fin k → Fin n)),
        ∏ i, Q z.1.1 (z.2 i) * Q z.1.2 (z.2 i) := by
    exact (Finset.sum_product _ _ (fun z : (Fin n × Fin n) × (Fin k → Fin n) =>
      ∏ i, Q z.1.1 (z.2 i) * Q z.1.2 (z.2 i))).symm
  rw [e2]
  let ψ : (Fin (k+2) ↪ Fin n) → (Fin n × Fin n) × (Fin k → Fin n) := fun f => ((f c0, f c1), fun i => f (lf i))
  have hψ : Function.Injective ψ := by
    intro f g hfg
    simp only [ψ, Prod.mk.injEq] at hfg
    ext a
    rcases cases3 a with rfl | rfl | ⟨i, rfl⟩
    · rw [hfg.1.1]
    · rw [hfg.1.2]
    · rw [congrFun hfg.2 i]
  have e3 : ∀ f : Fin (k+2) ↪ Fin n, ∏ i : Fin k, (q s(f c0, f (lf i)) * q s(f c1, f (lf i))) =
      ∏ i, Q (ψ f).1.1 ((ψ f).2 i) * Q (ψ f).1.2 ((ψ f).2 i) := by
    intro f
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [ψ, hQ]
    rw [if_neg, if_neg]
    · intro h; have := congrArg Fin.val (f.injective h); simp [c1, lf] at this
    · intro h; have := congrArg Fin.val (f.injective h); simp [c0, lf] at this
  simp_rw [e3]
  rw [← Finset.sum_image (f := fun z : (Fin n × Fin n) × (Fin k → Fin n) =>
    ∏ i, Q z.1.1 (z.2 i) * Q z.1.2 (z.2 i)) hψ.injOn]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z _; simp
  · intro z _ _; exact Finset.prod_nonneg fun i _ => mul_nonneg (hQ0 _ _) (hQ0 _ _)

theorem wc_const {k n : ℕ} (p : ℝ) :
    weightedCopies (HK k) (fun _ : Sym2 (Fin n) => p) = (n.descFactorial (k+2) : ℝ) * (p^2)^k := by
  classical
  unfold weightedCopies
  simp_rw [prod_edges]
  simp [Fintype.card_embedding_eq, sq]

theorem mf {k n : ℕ} (hk : 2 ≤ k) {p τ ℓ W : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 < τ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ + 1 ≤ Real.log (τ/p)) (hnp : (n:ℝ) * p^2 ≤ 1) (q : Sym2 (Fin n) → ℝ)
    (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1)
    (hW : ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, entropyCost p (q e) ≤ W)
    (h1 : τ * (2*W) ≤ 1) (h2 : τ * (2*W/ℓ) ≤ 1) :
    weightedCopies (HK k) q ≤ 168^k * (n:ℝ)^2 + (4*W/ℓ)^k := by
  classical
  set Q : Fin n → Fin n → ℝ := fun x u => if x = u then 0 else q s(x,u) with hQ
  have hQ0 : ∀ x u, 0 ≤ Q x u := fun x u => by
    simp only [hQ]; split_ifs; exacts [le_rfl, (hq _).1]
  have hQ1 : ∀ x u, Q x u ≤ 1 := fun x u => by
    simp only [hQ]; split_ifs; exacts [zero_le_one, (hq _).2]
  set K : Fin n → Fin n → ℝ := fun x u => if x = u then 0 else JJ p (q s(x,u)) with hK
  have hK0 : ∀ x u, 0 ≤ K x u := fun x u => by
    simp only [hK]; split_ifs; exacts [le_rfl, JJ_nn hp0 (hq _).1]
  have hKsum : ∑ x, ∑ u, K x u ≤ 2*W := by
    refine (sum_edges (fun e => JJ p (q e)) fun e => JJ_nn hp0 (hq e).1).trans ?_
    have : ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, JJ p (q e) ≤ W :=
      (Finset.sum_le_sum fun e _ => ent_ge hp1 (hq e).2).trans hW
    linarith
  have hKx : ∀ x, ∑ u, K x u ≤ 2*W := fun x =>
    (Finset.single_le_sum (f := fun x => ∑ u, K x u) (fun x _ => Finset.sum_nonneg fun u _ => hK0 x u)
      (Finset.mem_univ x)).trans hKsum
  set B : Fin n → Fin n → ℝ := fun x u => if τ < Q x u then Q x u else 0 with hB
  set A : Fin n → Fin n → ℝ := fun x u => if τ < Q x u then 0 else Q x u with hA
  have hAB : ∀ x u, Q x u = A x u + B x u := fun x u => by
    simp only [hA, hB]; split_ifs <;> ring
  have hA0 : ∀ x u, 0 ≤ A x u := fun x u => by simp only [hA]; split_ifs; exacts [le_rfl, hQ0 x u]
  have hB0 : ∀ x u, 0 ≤ B x u := fun x u => by simp only [hB]; split_ifs; exacts [hQ0 x u, le_rfl]
  have hB1 : ∀ x u, B x u ≤ 1 := fun x u => by simp only [hB]; split_ifs; exacts [hQ1 x u, zero_le_one]
  have hAτ : ∀ x u, A x u ≤ τ := fun x u => by
    simp only [hA]; split_ifs with h; exacts [hτ.le, not_lt.1 h]
  have hBK : ∀ x u, B x u * ℓ ≤ K x u := by
    intro x u
    simp only [hB]
    split_ifs with h
    · by_cases hxu : x = u
      · simp only [hQ, hxu, if_true] at h; linarith
      · simp only [hQ, if_neg hxu] at h ⊢
        simp only [hK, if_neg hxu]
        exact JB hp0 hτ hℓ h
    · rw [zero_mul]; exact hK0 x u
  have hAK : ∀ x u, A x u^2 ≤ 81*p^2 + τ * K x u := by
    intro x u
    have hpos : 0 ≤ 81*p^2 + τ * K x u := by have := hK0 x u; positivity
    simp only [hA]
    split_ifs with h
    · simpa using hpos
    · by_cases hxu : x = u
      · simp only [hQ, hxu, if_true]; subst hxu; simpa using hpos
      · simp only [hQ, if_neg hxu] at h ⊢
        simp only [hK, if_neg hxu]
        exact JA hp0 (hq _).1 (not_lt.1 h)
  set d : Fin n → ℝ := fun x => ∑ u, B x u with hd
  have hd0 : ∀ x, 0 ≤ d x := fun x => Finset.sum_nonneg fun u _ => hB0 x u
  set S : ℝ := ∑ x, d x with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => hd0 x
  have hSle : S ≤ 2*W/ℓ := by
    rw [le_div_iff₀ hℓ0, hS, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) hKsum
    rw [hd, Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ => hBK x u
  have hdS : ∀ x, d x ≤ S := fun x => Finset.single_le_sum (fun x _ => hd0 x) (Finset.mem_univ x)
  have hτS : τ * S ≤ 1 := (mul_le_mul_of_nonneg_left hSle hτ.le).trans h2
  have hA2 : ∀ x, ∑ u, A x u^2 ≤ 82 := by
    intro x
    calc ∑ u, A x u^2 ≤ ∑ u, (81*p^2 + τ * K x u) := Finset.sum_le_sum fun u _ => hAK x u
      _ = 81 * ((n:ℝ) * p^2) + τ * ∑ u, K x u := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
      _ ≤ 82 := by
          have := mul_le_mul_of_nonneg_left (hKx x) hτ.le
          linarith
  set R : Fin n → Fin n → ℝ := fun x y => ∑ u, B x u * B y u with hR
  have hR0 : ∀ x y, 0 ≤ R x y := fun x y => Finset.sum_nonneg fun u _ => mul_nonneg (hB0 x u) (hB0 y u)
  have hRx : ∀ x y, R x y ≤ d x := fun x y => Finset.sum_le_sum fun u _ => by
    nlinarith [hB0 x u, hB1 y u]
  have hRy : ∀ x y, R x y ≤ d y := fun x y => Finset.sum_le_sum fun u _ => by
    nlinarith [hB0 y u, hB1 x u]
  have hC : ∀ x y, ∑ u, Q x u * Q y u ≤ 84 + R x y := by
    intro x y
    have h3 : ∀ u, Q x u * Q y u ≤ (A x u^2 + A y u^2)/2 + τ * B y u + τ * B x u + B x u * B y u := by
      intro u
      rw [hAB x u, hAB y u]
      have a1 := mul_le_mul_of_nonneg_right (hAτ x u) (hB0 y u)
      have a2 := mul_le_mul_of_nonneg_right (hAτ y u) (hB0 x u)
      nlinarith [sq_nonneg (A x u - A y u)]
    refine (Finset.sum_le_sum fun u _ => h3 u).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have b1 := hA2 x
    have b2 := hA2 y
    have b3 := mul_le_mul_of_nonneg_left (hdS x) hτ.le
    have b4 := mul_le_mul_of_nonneg_left (hdS y) hτ.le
    change _ + τ * d y + τ * d x + R x y ≤ _
    linarith
  refine (wc_le q (fun e => (hq e).1) Q fun x u => rfl).trans ?_
  have hterm : ∀ x y, (∑ u, Q x u * Q y u)^k ≤ 168^k + 2^k * (d x^(k-1) * d y) := by
    intro x y
    have hQQ : 0 ≤ ∑ u, Q x u * Q y u := Finset.sum_nonneg fun u _ => mul_nonneg (hQ0 x u) (hQ0 y u)
    have c1 := pow_le_pow_left₀ hQQ (hC x y) k
    have c2 := add_pow_le (by norm_num : (0:ℝ) ≤ 84) (hR0 x y) k
    have c3 : (2:ℝ)^(k-1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
    have c4 : R x y^k ≤ d x^(k-1) * d y := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (hR0 x y) (hRx x y) _) (hRy x y) (hR0 x y) (pow_nonneg (hd0 x) _)
    have c5 : (168:ℝ)^k = 2^k * 84^k := by rw [← mul_pow]; norm_num
    have c6 : 0 ≤ (84:ℝ)^k + R x y^k := add_nonneg (by positivity) (pow_nonneg (hR0 x y) _)
    calc _ ≤ _ := c1
      _ ≤ _ := c2
      _ ≤ 2^k * (84^k + R x y^k) := mul_le_mul_of_nonneg_right c3 c6
      _ ≤ _ := by rw [c5, mul_add]; gcongr
  have hpow : ∑ x, d x^(k-1) ≤ S^(k-1) := by
    obtain ⟨j, hj⟩ : ∃ j, k - 1 = j+1 := ⟨k-2, by omega⟩
    rw [hj]
    calc ∑ x, d x^(j+1) ≤ ∑ x, S^j * d x := Finset.sum_le_sum fun x _ => by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hd0 x) (hdS x) _) (hd0 x)
      _ = S^(j+1) := by rw [← Finset.mul_sum, pow_succ]
  calc ∑ x, ∑ y, (∑ u, Q x u * Q y u)^k ≤ ∑ x, ∑ y, (168^k + 2^k * (d x^(k-1) * d y)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
    _ = 168^k * (n:ℝ)^2 + 2^k * ((∑ x, d x^(k-1)) * S) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        simp; ring
    _ ≤ 168^k * (n:ℝ)^2 + 2^k * (S^(k-1) * S) := by gcongr
    _ = 168^k * (n:ℝ)^2 + (2*S)^k := by
        rw [← pow_succ, show k - 1 + 1 = k by omega, mul_pow]
    _ ≤ _ := by
        gcongr
        calc 2*S ≤ 2*(2*W/ℓ) := by linarith
          _ = _ := by ring


theorem desc_lb {n k : ℕ} (hn : 2 * (k+3)^2 ≤ n) :
    (n:ℝ)^2 / 4 ≤ (n.descFactorial (k+2) : ℝ) * (pp n^2)^k := by
  have hnr : 2 * ((k:ℝ)+3)^2 ≤ n := by exact_mod_cast hn
  have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
  have hn0 : (0:ℝ) < n := by nlinarith
  have h1 : ((n:ℝ) - k - 1)^(k+2) ≤ (n.descFactorial (k+2) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial n (k+2)
    have e : (((n + 1 - (k+2) : ℕ)) : ℝ) = (n:ℝ) - k - 1 := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
    rw [← e]; exact_mod_cast h
  have hb : 0 ≤ (n:ℝ) - k - 1 := by nlinarith
  have h2 : (1/2:ℝ) ≤ (((n:ℝ) - k - 1)/(n+2))^k := by
    have e : ((n:ℝ) - k - 1)/(n+2) = 1 + (-((k:ℝ)+3)/(n+2)) := by field_simp; ring
    have hle : ((k:ℝ)+3)/(n+2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h := one_add_mul_le_pow (a := -((k:ℝ)+3)/(n+2)) (by rw [neg_div]; linarith) k
    rw [e]
    refine le_trans ?_ h
    rw [neg_div]
    have : (k:ℝ) * (((k:ℝ)+3)/(n+2)) ≤ 1/2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h3 : (n:ℝ)^2/2 ≤ ((n:ℝ) - k - 1)^2 := by nlinarith
  rw [pp_sq]
  calc (n:ℝ)^2/4 = (n:ℝ)^2/2 * (1/2) := by ring
    _ ≤ ((n:ℝ) - k - 1)^2 * (((n:ℝ) - k - 1)/(n+2))^k := mul_le_mul h3 h2 (by norm_num) (by positivity)
    _ = ((n:ℝ) - k - 1)^(k+2) * (1/((n:ℝ)+2))^k := by rw [div_pow, div_pow, one_pow]; ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 2000000 in
theorem main_est (j m : ℕ) (hj : j = 2000) (hm : 1000000 ≤ m) :
    ¬ ((1 - 1/2 : ℝ) * variationalCost (HK (2*j)) (m^j) (pp (m^j)) ((2*2000^(2*j)) * (1-1/2)) ≤
      -Real.log (upperTail (HK (2*j)) (m^j) (pp (m^j)) (2*2000^(2*j)))) := by
  classical
  intro hcon
  obtain ⟨k, hk⟩ : ∃ k, k = 2*j := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = m^j := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (m:ℝ) := ⟨_, rfl⟩
  rw [← hk, ← hn] at hcon
  have hmr : (1000000:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hk4 : k = 4000 := by omega
  have hkr : (k:ℝ) = 4000 := by rw [hk4]; norm_num
  have hn2 : (n:ℝ)^2 = (m:ℝ)^k := by rw [hn, hk]; push_cast; rw [← pow_mul, mul_comm]
  have hnm2 : m^2 ≤ n := hn ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have hnm12 : m^12 ≤ n := hn ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have hnm2r : (m:ℝ)^2 ≤ n := by exact_mod_cast hnm2
  have hnm12r : (m:ℝ)^12 ≤ n := by exact_mod_cast hnm12
  have hn0 : (0:ℝ) < n := by nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hm0]
    linarith [Real.exp_one_lt_d9]
  have hLm : L ≤ m := by rw [hL]; linarith [Real.log_le_sub_one_of_pos hm0]
  -- upper bound for -log P
  have hup : -Real.log (upperTail (HK k) n (pp n) (2*2000^k)) ≤ 13000 * m * L := by
    obtain ⟨N, hN⟩ : ∃ N, n = N + 2 := ⟨n - 2, by nlinarith [Nat.sub_add_cancel (show 2 ≤ n by nlinarith)]⟩
    set D := 6000 * m + k with hD
    have hdesc : (1 + (2*2000^k : ℝ)) * ((N+2 : ℕ) : ℝ)^(k+2) * pp (N+2)^(2*k) ≤ D.descFactorial k := by
      rw [← hN, pow_mul (pp n), pp_sq]
      have e1 : (n:ℝ)^(k+2) * (1/((n:ℝ)+2))^k ≤ (m:ℝ)^k := by
        rw [← hn2, pow_add]
        have : (n:ℝ)^k * (1/((n:ℝ)+2))^k ≤ 1 := by
          rw [← mul_pow]
          apply pow_le_one₀ (by positivity)
          rw [mul_one_div, div_le_one (by positivity)]; linarith
        nlinarith [sq_nonneg (n:ℝ)]
      have e2 : (1 + 2*2000^k : ℝ) ≤ 6000^k := by
        have h1 : (1:ℝ) ≤ 2000^k := one_le_pow₀ (by norm_num)
        have h3 : (3:ℝ) ≤ 3^k := le_self_pow₀ (by norm_num) (by omega)
        calc (1 + 2*2000^k : ℝ) ≤ 3 * 2000^k := by linarith
          _ ≤ 3^k * 2000^k := by gcongr
          _ = 6000^k := by rw [← mul_pow]; norm_num
      have e3 : ((6000:ℝ)*m)^k ≤ D.descFactorial k := by
        have h := Nat.pow_sub_le_descFactorial D k
        have h2 : (6000*m)^k ≤ (D+1-k)^k := Nat.pow_le_pow_left (by omega) k
        exact_mod_cast h2.trans h
      calc _ = (1 + 2*2000^k : ℝ) * ((n:ℝ)^(k+2) * (1/((n:ℝ)+2))^k) := by ring
        _ ≤ 6000^k * (m:ℝ)^k := mul_le_mul e2 e1 (by positivity) (by positivity)
        _ = (6000*(m:ℝ))^k := by rw [mul_pow]
        _ ≤ _ := e3
    have h := neglog (k := k) (N := N) (D := D) (δ := 2*2000^k) (by omega) (by
      have : 2*D + 6 ≤ m^2 := by rw [hD]; nlinarith
      omega) hdesc
    rw [← hN] at h
    have hDr : (D:ℝ) ≤ 6001 * m := by rw [hD]; push_cast; rw [hkr]; linarith
    have hD1 : (0:ℝ) < D := by rw [hD]; push_cast; positivity
    have hlog : Real.log (2*D) ≤ 2 * L := by
      rw [hL, show 2 * Real.log (m:ℝ) = Real.log ((m:ℝ)^2) by rw [Real.log_pow]; norm_num]
      apply Real.log_le_log (by positivity); nlinarith
    have h3 : (D:ℝ) * Real.log (2*D) ≤ 6001 * m * (2*L) :=
      (mul_le_mul_of_nonneg_left hlog hD1.le).trans (mul_le_mul_of_nonneg_right hDr (by linarith))
    nlinarith [mul_le_mul hmr hL1 (by norm_num) hm0.le]
  -- lower bound for the variational cost
  have hlow : 30000 * m * L ≤ variationalCost (HK k) n (pp n) ((2*2000^k) * (1-1/2)) := by
    have hδ : (2*2000^k : ℝ) * (1 - 1/2) = 2000^k := by ring
    rw [hδ]
    unfold variationalCost
    have hdl := desc_lb (n := n) (k := k) (by rw [hk4]; nlinarith)
    apply le_csInf
    · refine ⟨_, fun _ => 1, fun _ => by simp, ?_, rfl⟩
      rw [wc_const, wc_const, pp_sq, one_pow, one_pow, mul_one]
      have e2 : (1 + 2000^k : ℝ) ≤ 4000^k := by
        have h1 : (1:ℝ) ≤ 2000^k := one_le_pow₀ (by norm_num)
        have h3 : (2:ℝ) ≤ 2^k := le_self_pow₀ (by norm_num) (by omega)
        calc (1 + 2000^k : ℝ) ≤ 2 * 2000^k := by linarith
          _ ≤ 2^k * 2000^k := by gcongr
          _ = 4000^k := by rw [← mul_pow]; norm_num
      have e3 : (1 + 2000^k : ℝ) * (1/((n:ℝ)+2))^k ≤ 1 := by
        calc _ ≤ (4000:ℝ)^k * (1/((n:ℝ)+2))^k := by gcongr
          _ = (4000 * (1/((n:ℝ)+2)))^k := by rw [mul_pow]
          _ ≤ 1 := by
            apply pow_le_one₀ (by positivity)
            rw [mul_one_div, div_le_one (by positivity)]; nlinarith
      have e4 : (0:ℝ) ≤ n.descFactorial (k+2) := by positivity
      nlinarith
    · rintro r ⟨q, hq, hc, rfl⟩
      by_contra hlt
      push Not at hlt
      set p := pp n
      have hp0 : 0 < p := pp_pos n
      have hp1 : p < 1 := pp_lt n
      set τ := Real.sqrt p with hτ
      have hτ0 : 0 < τ := Real.sqrt_pos.2 hp0
      have hτ2 : τ^2 = p := Real.sq_sqrt hp0.le
      have hτ4 : τ^4 = 1/((n:ℝ)+2) := by
        rw [show τ^4 = (τ^2)^2 by ring, hτ2]; exact pp_sq n
      have hτm : τ * (m:ℝ)^3 ≤ 1 := by
        have : (τ * (m:ℝ)^3)^4 ≤ 1 := by
          rw [mul_pow, hτ4, ← pow_mul, one_div, inv_mul_le_iff₀ (by positivity)]; norm_num; linarith
        by_contra h
        push Not at h
        have := one_lt_pow₀ h (by norm_num : (4:ℕ) ≠ 0)
        linarith
      have hlogτ : 500 * L ≤ Real.log (τ/p) := by
        have e : τ/p = τ⁻¹ := by rw [← hτ2]; field_simp
        have h4 : 4 * Real.log τ = - Real.log ((n:ℝ)+2) := by
          have := congrArg Real.log hτ4
          rw [Real.log_pow, one_div, Real.log_inv] at this
          exact_mod_cast this
        have h5 : Real.log (n:ℝ) ≤ Real.log ((n:ℝ)+2) := Real.log_le_log hn0 (by linarith)
        have h6 : Real.log (n:ℝ) = 2000 * L := by
          rw [hn]; push_cast; rw [Real.log_pow, hj, ← hL]; norm_num
        rw [e, Real.log_inv]; linarith
      have hnp : (n:ℝ) * p^2 ≤ 1 := by
        rw [show p^2 = 1/((n:ℝ)+2) from pp_sq n, mul_one_div, div_le_one (by positivity)]; linarith
      have hL0 : 0 < L := by linarith
      have hWm : 2 * (30000 * m * L) ≤ (m:ℝ)^3 := by
        have : m * L ≤ (m:ℝ)*m := by gcongr
        nlinarith [sq_nonneg (m:ℝ)]
      have hWℓ : 2 * (30000 * m * L) / (400 * L) = 150 * m := by field_simp; norm_num
      have hWℓ' : 4 * (30000 * m * L) / (400 * L) = 300 * m := by field_simp; norm_num
      have hmf := mf (k := k) (n := n) (by omega) (p := p) (τ := τ) (ℓ := 400*L) (W := 30000*m*L) hp0 hp1 hτ0
        (by positivity) (by linarith) hnp q hq (by
          refine le_trans (le_of_eq ?_) hlt.le
          exact Finset.sum_congr (by ext; simp) fun _ _ => rfl)
        ((mul_le_mul_of_nonneg_left hWm hτ0.le).trans hτm) (by
          rw [hWℓ]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ0.le) hτm
          nlinarith [sq_nonneg (m:ℝ)])
      rw [hWℓ', mul_pow 300, ← hn2] at hmf
      rw [wc_const] at hc
      have h7 : (2000:ℝ)^k * ((n:ℝ)^2/4) ≤ (1 + 2000^k) * ((n.descFactorial (k+2) : ℝ) * (p^2)^k) := by
        apply mul_le_mul _ hdl (by positivity) (by positivity); linarith
      have h8 := (h7.trans hc).trans hmf
      have h9 : (168:ℝ)^k + 300^k ≤ 468^k := by
        have := pow_add_pow_le (by norm_num : (0:ℝ) ≤ 168) (by norm_num : (0:ℝ) ≤ 300) (show k ≠ 0 by omega)
        norm_num at this ⊢; exact this
      have h10 : (4:ℝ) * 468^k < 2000^k := by
        have h3 : (4:ℝ) ≤ 4^k := le_self_pow₀ (by norm_num) (by omega)
        calc (4:ℝ) * 468^k ≤ 4^k * 468^k := by gcongr
          _ = 1872^k := by rw [← mul_pow]; norm_num
          _ < 2000^k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      have hnn : 0 < (n:ℝ)^2 := by positivity
      nlinarith
  have : 0 < (m:ℝ) * L := by positivity
  nlinarith

end OMA.Aux250305311

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_05311.main) := by
  classical
  intro h
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = 2000 := ⟨_, rfl⟩
  have hk : 3 ≤ 2*j := by omega
  have hd := OMA.Aux250305311.maxdeg (2*j)
  have hm := h (2*j+2) (OMA.Aux250305311.HK (2*j)) (OMA.Aux250305311.strict _ (by omega)) (by omega)
    (OMA.Aux250305311.frac _ (by omega)) (1/2) (2*2000^(2*j)) (by constructor <;> norm_num) (by positivity)
    OMA.Aux250305311.pp (fun n => ⟨OMA.Aux250305311.pp_pos n, OMA.Aux250305311.pp_lt n⟩)
    (OMA.Aux250305311.tend1 _ (by omega))
    (by
      rw [OMA.Aux250305311.edge_ncard]
      exact OMA.Aux250305311.tend2 (2*j) _)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hm
  have hle : N0 ≤ (N0 + 1000000)^j := le_trans (by omega) (Nat.le_self_pow (by omega) (N0 + 1000000))
  exact OMA.Aux250305311.main_est j (N0 + 1000000) hj (by omega) (hN0 _ hle).1
