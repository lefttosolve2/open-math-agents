import FormalConjectures.ErdosProblems.«1206»

-- Reduction Erdos1206.erdos_1206.parts.i.R3 of Erdős Problem 1206 — i
-- Credit: @vovakirdan

/-!
# Sparse pair covers for collisions between sums of cubes

A collision on four distinct cubes may be marked by any one of the
six pairs among them. The same marked pair is allowed to serve
arbitrarily many collisions. We need only linearly many marks on a
positive proportion of the cubes. A complement Turán argument makes
all marks disappear while preserving positive density.

A repeated summand on either side leads to the separate classical
equation of Euler. See Darmon and Granville, On the equations
z^m = F(x,y) and Ax^p + By^q = Cz^r, section 2.1.
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos1206_erdos_1206_parts_i_R3

/-- Linear pair cover. No restriction is imposed on the number of
four-term collisions, or how often a fixed edge is used. -/
def H1 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∃ T : Finset ℕ, T ⊆ (Finset.Icc 1 N).image (fun n => n^3) ∧ N ≤ k*T.card ∧
      ∃ G : SimpleGraph T, G.edgeFinset.card ≤ k*T.card ∧
        ∀ a b c d : T, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          a.val + b.val = c.val + d.val →
          G.Adj a b ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d ∨ G.Adj c d

/-- No nonconstant three-term arithmetic progression of positive cubes. -/
def H2 : Prop :=
  ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z → x^3 + y^3 = z^3 + z^3 → x = y

lemma sparse_bound {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (h : G.edgeFinset.card ≤ k * Fintype.card V) :
    Fintype.card V ≤ (2*k+1)*G.indepNum := by
  let n := Fintype.card V
  let r := G.indepNum
  by_cases hn : n = 0
  · change n ≤ _
    omega
  have cf : Gᶜ.CliqueFree (r+1) := by
    intro t ht
    have hc : t.card ≤ Gᶜ.cliqueNum := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq, cliqueNum_compl] at hc
    exact (Nat.not_succ_le_self r) hc
  have hr : 0 < r := by
    by_contra hzero
    rw [show r = 0 by omega, zero_add, cliqueFree_one, ← Fintype.card_eq_zero_iff] at cf
    exact hn cf
  have ht : Gᶜ.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card := by
    rw [card_edgeFinset_turanGraph]
    exact cf.card_edgeFinset_le
  have htu : 2*r*Gᶜ.edgeFinset.card ≤ (r-1)*n^2 :=
    (Nat.mul_le_mul_left _ ht).trans mul_card_edgeFinset_turanGraph_le
  have hc : n.choose 2 ≤ G.edgeFinset.card + Gᶜ.edgeFinset.card := by
    calc
      _ = (⊤ : SimpleGraph V).edgeFinset.card := card_edgeFinset_top_eq_card_choose_two.symm
      _ ≤ (G.edgeFinset ∪ Gᶜ.edgeFinset).card := by
        apply Finset.card_le_card
        intro e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [mem_edgeFinset,mem_edgeSet,top_adj,mem_union,compl_adj]
          tauto
      _ ≤ _ := Finset.card_union_le _ _
  have hb : n*(n-1) ≤ 2*(k*n+Gᶜ.edgeFinset.card) := by
    have hw : n.choose 2 ≤ k*n+Gᶜ.edgeFinset.card := hc.trans (Nat.add_le_add_right h _)
    rw [Nat.choose_two_right] at hw
    simpa only [Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd] using Nat.mul_le_mul_left 2 hw
  change n ≤ (2*k+1)*r
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  have he : n*(n-1)+n = n^2 := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), sq]
  have hr' : (r-1)*n^2+n^2 = r*n^2 := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  nlinarith only [htu, hr', congrArg (fun x => r*x) he, Nat.mul_le_mul_left r hb]

lemma no_repetition (hp : H2) {N : ℕ} {T : Finset ℕ}
    (hT : T ⊆ (Finset.Icc 1 N).image (fun n => n^3)) (a b c : T)
    (he : a.val+b.val=c.val+c.val) : a = b := by
  obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp (hT a.property)
  obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp (hT b.property)
  obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp (hT c.property)
  have hxy := hp x y z (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hy).1
    (Finset.mem_Icc.mp hz).1 (by rw [ex,ey,ez]; exact he)
  exact Subtype.ext (ex.symm.trans (hxy ▸ ey))

theorem main : H1 → H2 → type_of% @Erdos1206.erdos_1206.parts.i := by
  intro cover hp
  obtain ⟨k,hk,h⟩ := cover
  refine ⟨((k : ℝ) * (2*k+1))⁻¹, by positivity, ?_⟩
  filter_upwards [h] with N hN
  obtain ⟨T,hT,ht,G,hg,hcover⟩ := hN
  obtain ⟨U,hu⟩ := G.exists_isNIndepSet_indepNum
  have hcard : T.card ≤ (2*k+1)*U.card := by
    rw [hu.card_eq]
    simpa using sparse_bound G k (by simpa using hg)
  let S := U.image (fun a : T => a.val)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact hT a.property
  · intro x hx z hz y hy w hw he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    change a.val + b.val = c.val + d.val at he
    by_contra bad
    have hab : a ≠ b := by
      rintro rfl
      have hcd := no_repetition hp hT c d a he.symm
      subst d
      omega
    have hcd : c ≠ d := by
      rintro rfl
      exact hab (no_repetition hp hT a b c he)
    have hac : a ≠ c := by rintro rfl; omega
    have had : a ≠ d := by rintro rfl; omega
    have hbc : b ≠ c := by rintro rfl; omega
    have hbd : b ≠ d := by rintro rfl; omega
    have hi := hu.isIndepSet
    exact (hcover a b c d hab hac had hbc hbd hcd he).elim (hi ha hb hab) fun h =>
      h.elim (hi ha hc hac) fun h => h.elim (hi ha hd had) fun h =>
        h.elim (hi hb hc hbc) fun h => h.elim (hi hb hd hbd) (hi hc hd hcd)
  · have hs : S.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [hs, inv_mul_le_iff₀ (by positivity)]
    have hb := ht.trans (Nat.mul_le_mul_left k hcard)
    rw [← mul_assoc] at hb
    exact_mod_cast hb

end OMA.R_Erdos1206_erdos_1206_parts_i_R3
