import OMAReductions.R_Erdos617_erdos_617_R3
import Mathlib

/-!
# Brooks' theorem for `r`-regular graphs on `r^2 + 1` vertices (`Erdos617.erdos_617.R3.H1`)

Every `r`-regular graph `G` (`r ≥ 3`) on `r^2 + 1` vertices either contains a clique `K_{r+1}`
or is `r`-colorable (by Lovász's 1975 proof of Brooks' theorem), in which case the largest
color class is an independent set of size at least `⌈(r^2 + 1) / r⌉ = r + 1`.
-/

namespace OMA.P_Erdos617_erdos_617_R3_H1

open Finset SimpleGraph
open scoped Classical

section Brooks

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Reachability inside a vertex subset `W`. -/
private def ReachIn (W : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ G.Adj a b) u v

private lemma reachIn_symm {W : Finset V} {u v : V} (h : ReachIn G W u v) : ReachIn G W v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩).trans ih

private lemma reachIn_mono {W₁ W₂ : Finset V} (hsub : W₁ ⊆ W₂) {u v : V}
    (h : ReachIn G W₁ u v) : ReachIn G W₂ u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact ih.tail ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

/-- Degree of `u` inside a vertex subset `W`. -/
private def degIn (W : Finset V) (u : V) : ℕ :=
  (W.filter (G.Adj u)).card

private lemma degIn_mono {W₁ W₂ : Finset V} (hsub : W₁ ⊆ W₂) (u : V) :
    degIn G W₁ u ≤ degIn G W₂ u :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

private lemma degIn_erase_adj {W : Finset V} {u v : V} (hv : v ∈ W) (hadj : G.Adj u v) :
    degIn G (W.erase v) u + 1 = degIn G W u := by
  unfold degIn
  have hmem : v ∈ W.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hv, hadj⟩
  have heq : (W.erase v).filter (G.Adj u) = (W.filter (G.Adj u)).erase v := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq, Finset.card_erase_add_one hmem]

/-- Proper `r`-coloring on a vertex subset `W`. -/
private def ProperOn (r : ℕ) (W : Finset V) (c : V → Fin r) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → c u ≠ c v

private def ColorableOn (r : ℕ) (W : Finset V) : Prop :=
  ∃ c : V → Fin r, ProperOn G r W c

/-- Shortcut lemma: if a walk in `W` avoids `u₀` until hitting `u₀`, the vertex just before
the first visit to `u₀` is reachable from the start in `W.erase u₀` and is adjacent to `u₀`. -/
private lemma reachIn_erase_or_adj {W : Finset V} {u₀ a b : V} (ha : a ∈ W) (hau : a ≠ u₀)
    (h : ReachIn G W a b) :
    (b ≠ u₀ ∧ ReachIn G (W.erase u₀) a b) ∨
      ∃ w ∈ W.erase u₀, ReachIn G (W.erase u₀) a w ∧ G.Adj w u₀ := by
  induction h with
  | refl => exact Or.inl ⟨hau, .refl⟩
  | @tail c d _ hstep ih =>
    rcases ih with ⟨hcu, hreach⟩ | ⟨w, hw, hrw, hadj⟩
    · by_cases hdu : d = u₀
      · subst hdu
        exact Or.inr ⟨c, Finset.mem_erase.mpr ⟨hcu, hstep.1⟩, hreach, hstep.2.2⟩
      · exact Or.inl ⟨hdu, hreach.tail ⟨Finset.mem_erase.mpr ⟨hcu, hstep.1⟩,
          Finset.mem_erase.mpr ⟨hdu, hstep.2.1⟩, hstep.2.2⟩⟩
    · exact Or.inr ⟨w, hw, hrw, hadj⟩

/-- Peeling greedy extension: if `cF` is proper on `F`, `U` is disjoint from `F`, every `v ∈ U`
has `deg_{U ∪ F}(v) ≤ r` and reaches some `w ∈ U` with `deg_{U ∪ F}(w) < r` inside `U`,
then `cF` extends to a proper `r`-coloring of `U ∪ F`. -/
private lemma peel_extend {r : ℕ} (F : Finset V) (cF : V → Fin r) (hcF : ProperOn G r F cF) :
    ∀ n : ℕ, ∀ U : Finset V, U.card = n → Disjoint U F →
      (∀ v ∈ U, degIn G (U ∪ F) v ≤ r) →
      (∀ v ∈ U, ∃ w ∈ U, ReachIn G U v w ∧ degIn G (U ∪ F) w < r) →
      ∃ c : V → Fin r, (∀ a ∈ F, c a = cF a) ∧ ProperOn G r (U ∪ F) c := by
  intro n
  induction n with
  | zero =>
    intro U hcard _ _ _
    have hU : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU
    exact ⟨cF, fun _ _ => rfl, by simpa using hcF⟩
  | succ n ih =>
    intro U hcard hdisj hdeg hreach
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨u₀, hu₀, _, hdu₀⟩ := hreach v₀ hv₀
    let U' := U.erase u₀
    have hU'_card : U'.card = n := by
      dsimp only [U']
      rw [Finset.card_erase_of_mem hu₀, hcard]
      omega
    have hU'_disj : Disjoint U' F := hdisj.mono_left (Finset.erase_subset _ _)
    have hUF_sub : U' ∪ F ⊆ U ∪ F := Finset.union_subset_union_left (Finset.erase_subset _ _)
    have hU'_deg : ∀ v ∈ U', degIn G (U' ∪ F) v ≤ r := fun v hv =>
      (degIn_mono G hUF_sub v).trans (hdeg v (Finset.mem_of_mem_erase hv))
    have hU'_reach : ∀ v ∈ U', ∃ w ∈ U', ReachIn G U' v w ∧ degIn G (U' ∪ F) w < r := by
      intro v hv
      have hvU := Finset.mem_of_mem_erase hv
      have hvu₀ := (Finset.mem_erase.mp hv).1
      obtain ⟨w, hwU, hrvw, hdw⟩ := hreach v hvU
      rcases reachIn_erase_or_adj G hvU hvu₀ hrvw with ⟨hwu₀, hr'⟩ | ⟨w', hw', hr', hadj⟩
      · exact ⟨w, Finset.mem_erase.mpr ⟨hwu₀, hwU⟩, hr',
          lt_of_le_of_lt (degIn_mono G hUF_sub w) hdw⟩
      · refine ⟨w', hw', hr', ?_⟩
        have hu₀_not_F : u₀ ∉ F := Finset.disjoint_left.mp hdisj hu₀
        have heq_erase : (U ∪ F).erase u₀ = U' ∪ F := by
          ext x
          simp only [U', Finset.mem_erase, Finset.mem_union]
          constructor
          · rintro ⟨hne, hx | hx⟩
            · exact Or.inl ⟨hne, hx⟩
            · exact Or.inr hx
          · rintro (⟨hne, hx⟩ | hx)
            · exact ⟨hne, Or.inl hx⟩
            · exact ⟨fun h => hu₀_not_F (h ▸ hx), Or.inr hx⟩
        have hdrop := degIn_erase_adj G (Finset.mem_union_left F hu₀) hadj
        rw [heq_erase] at hdrop
        have hle := hdeg w' (Finset.mem_of_mem_erase hw')
        omega
    obtain ⟨c', hc'F, hc'prop⟩ := ih U' hU'_card hU'_disj hU'_deg hU'_reach
    -- Pick a color for u₀ avoiding its neighbors in U' ∪ F
    let nbrs := (U' ∪ F).filter (G.Adj u₀)
    have hnbrs_lt : (nbrs.image c').card < r := by
      calc (nbrs.image c').card ≤ nbrs.card := Finset.card_image_le
        _ = degIn G (U' ∪ F) u₀ := rfl
        _ ≤ degIn G (U ∪ F) u₀ := degIn_mono G hUF_sub u₀
        _ < r := hdu₀
    have hex_col : ∃ col : Fin r, col ∉ nbrs.image c' := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin r)) ⊆ nbrs.image c' := fun x _ => hall x
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨col, hcol⟩ := hex_col
    refine ⟨Function.update c' u₀ col, ?_, ?_⟩
    · intro a ha
      have hne : a ≠ u₀ := fun h => Finset.disjoint_left.mp hdisj hu₀ (h ▸ ha)
      rw [Function.update_of_ne hne, hc'F a ha]
    · intro a ha b hb hadj
      have hUF_eq : U ∪ F = insert u₀ (U' ∪ F) := by
        ext x
        simp only [U', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hxu : x = u₀
        · subst hxu; simp [hu₀]
        · simp [hxu]
      rw [hUF_eq] at ha hb
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact False.elim (G.loopless.irrefl _ hadj)
      · have hne : b ≠ a := hadj.ne.symm
        rw [Function.update_self, Function.update_of_ne hne]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb', hadj⟩, heq.symm⟩)
      · have hne : a ≠ b := hadj.ne
        rw [Function.update_self, Function.update_of_ne hne]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha', hadj.symm⟩, heq⟩)
      · have hna : a ≠ u₀ := fun h => by
          rw [h] at ha'
          rcases Finset.mem_union.mp ha' with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact Finset.disjoint_left.mp hdisj hu₀ h2
        have hnb : b ≠ u₀ := fun h => by
          rw [h] at hb'
          rcases Finset.mem_union.mp hb' with h1 | h2
          · exact (Finset.mem_erase.mp h1).1 rfl
          · exact Finset.disjoint_left.mp hdisj hu₀ h2
        rw [Function.update_of_ne hna, Function.update_of_ne hnb]
        exact hc'prop a ha' b hb' hadj

/-- Case B coloring: if `x, y, z ∈ W` satisfy `x ~ y`, `x ~ z`, `y ≠ z`, `y ≁ z`, and
`(W.erase y).erase z` is connected, and every vertex in `W` has `deg_W ≤ r`, then `ColorableOn G r W`. -/
private lemma color_from_cherry {r : ℕ} (hr : 1 ≤ r) {W : Finset V} {x y z : V}
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (hyz : y ≠ z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hnyz : ¬ G.Adj y z)
    (hdeg : ∀ v ∈ W, degIn G W v ≤ r)
    (hconn : ∀ u ∈ (W.erase y).erase z, ∀ v ∈ (W.erase y).erase z,
      ReachIn G ((W.erase y).erase z) u v) :
    ColorableOn G r W := by
  let F : Finset V := {y, z}
  let W₀ : Finset V := (W.erase y).erase z
  let U : Finset V := W₀.erase x
  have hxy_ne : x ≠ y := hxy.ne
  have hxz_ne : x ≠ z := hxz.ne
  have hxW₀ : x ∈ W₀ := Finset.mem_erase.mpr ⟨hxz_ne, Finset.mem_erase.mpr ⟨hxy_ne, hx⟩⟩
  have hdisj : Disjoint U F := by
    rw [Finset.disjoint_left]
    intro a ha hF
    have haW₀ := Finset.mem_of_mem_erase ha
    rcases Finset.mem_insert.mp hF with rfl | hF'
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase haW₀)).1 rfl
    · rw [Finset.mem_singleton] at hF'
      subst hF'
      exact (Finset.mem_erase.mp haW₀).1 rfl
  have hUF_eq : U ∪ F = W.erase x := by
    ext a
    simp only [U, W₀, F, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    by_cases hax : a = x
    · subst hax; simp [hxy_ne, hxz_ne]
    · by_cases hay : a = y
      · subst hay; simp [hy, hax]
      · by_cases haz : a = z
        · subst haz; simp [hz, hax]
        · simp [hax, hay, haz]
  let cF : V → Fin r := fun _ => ⟨0, hr⟩
  have hcF : ProperOn G r F cF := by
    intro a ha b hb hadj
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact False.elim (G.loopless.irrefl _ hadj)
    · rw [Finset.mem_singleton] at hb'; subst hb'; exact False.elim (hnyz hadj)
    · rw [Finset.mem_singleton] at ha'; subst ha'; exact False.elim (hnyz hadj.symm)
    · rw [Finset.mem_singleton] at ha' hb'; subst ha' hb'; exact False.elim (G.loopless.irrefl _ hadj)
  have hU_deg : ∀ v ∈ U, degIn G (U ∪ F) v ≤ r := by
    intro v hv
    rw [hUF_eq]
    exact (degIn_mono G (Finset.erase_subset x W) v).trans
      (hdeg v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))))
  have hU_reach : ∀ v ∈ U, ∃ w ∈ U, ReachIn G U v w ∧ degIn G (U ∪ F) w < r := by
    intro v hv
    have hvW₀ := Finset.mem_of_mem_erase hv
    have hvx := (Finset.mem_erase.mp hv).1
    have hreach := hconn v hvW₀ x hxW₀
    rcases reachIn_erase_or_adj G hvW₀ hvx hreach with ⟨hcontra, _⟩ | ⟨w, hw, hrw, hadj⟩
    · exact False.elim (hcontra rfl)
    · refine ⟨w, hw, hrw, ?_⟩
      rw [hUF_eq]
      have hdrop := degIn_erase_adj G hx hadj
      have hwW : w ∈ W := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
      have hle := hdeg w hwW
      omega
  obtain ⟨c', hc'F, hc'prop⟩ := peel_extend G F cF hcF U.card U rfl hdisj hU_deg hU_reach
  -- Now color x: y and z are both neighbors of x in W.erase x with the SAME color 0!
  rw [hUF_eq] at hc'prop
  let nbrs := (W.erase x).filter (G.Adj x)
  have hy_nbr : y ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxy_ne.symm, hy⟩, hxy⟩
  have hz_nbr : z ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxz_ne.symm, hz⟩, hxz⟩
  have hc'y : c' y = ⟨0, hr⟩ := hc'F y (Finset.mem_insert_self y _)
  have hc'z : c' z = ⟨0, hr⟩ := hc'F z (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  have himg_eq : nbrs.image c' = (nbrs.erase z).image c' := by
    ext col
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases haz : a = z
      · subst haz
        exact ⟨y, ⟨hyz, hy_nbr⟩, hc'y.trans hc'z.symm⟩
      · exact ⟨a, ⟨haz, ha⟩, rfl⟩
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  have hcard_lt : (nbrs.image c').card < r := by
    rw [himg_eq]
    have h1 : ((nbrs.erase z).image c').card ≤ (nbrs.erase z).card := Finset.card_image_le
    have h2 : (nbrs.erase z).card + 1 = nbrs.card := Finset.card_erase_add_one hz_nbr
    have h3 : nbrs.card ≤ degIn G W x := degIn_mono G (Finset.erase_subset x W) x
    have h4 : degIn G W x ≤ r := hdeg x hx
    omega
  have hex_col : ∃ col : Fin r, col ∉ nbrs.image c' := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin r)) ⊆ nbrs.image c' := fun a _ => hall a
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨col, hcol⟩ := hex_col
  refine ⟨Function.update c' x col, ?_⟩
  intro a ha b hb hadj
  by_cases hax : a = x <;> by_cases hbx : b = x
  · subst hax hbx; exact False.elim (G.loopless.irrefl _ hadj)
  · subst hax
    rw [Function.update_self, Function.update_of_ne hbx]
    intro heq
    exact hcol (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbx, hb⟩, hadj⟩, heq.symm⟩)
  · subst hbx
    rw [Function.update_self, Function.update_of_ne hax]
    intro heq
    exact hcol (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hax, ha⟩, hadj.symm⟩, heq⟩)
  · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
    exact hc'prop a (Finset.mem_erase.mpr ⟨hax, ha⟩) b (Finset.mem_erase.mpr ⟨hbx, hb⟩) hadj

/-- Boundary of `A` inside `W'`. -/
private def bdry (W' A : Finset V) : Finset V :=
  (W' \ A).filter (fun c => ∃ a ∈ A, G.Adj a c)

/-- Eliminating visits to `A` from a walk in `W'` when `bdry G W' A ⊆ {c₀}`. -/
private lemma shortcut_outside {W' A : Finset V} {c₀ : V} (hc₀ : c₀ ∈ W' \ A)
    (hbdry : ∀ v ∈ bdry G W' A, v = c₀) :
    ∀ {u v : V}, u ∈ W' \ A → v ∈ W' \ A → ReachIn G W' u v → ReachIn G (W' \ A) u v := by
  intro u v hu hv hreach
  -- Show by induction on ReachIn G W' that for any w ∈ W', either w ∈ W' \ A and ReachIn (W'\A) u w,
  -- or w ∈ A and ReachIn (W'\A) u c₀.
  have hgen : ∀ {w : V}, ReachIn G W' u w →
      (w ∈ W' \ A → ReachIn G (W' \ A) u w) ∧
      (w ∈ A → ReachIn G (W' \ A) u c₀) := by
    intro w hr
    induction hr with
    | refl =>
      refine ⟨fun _ => .refl, fun hA => False.elim ((Finset.mem_sdiff.mp hu).2 hA)⟩
    | @tail a b _ hstep ih =>
      constructor
      · intro hb
        by_cases haA : a ∈ A
        · have hbc₀ : b = c₀ := hbdry b (Finset.mem_filter.mpr ⟨hb, a, haA, hstep.2.2⟩)
          rw [hbc₀]
          exact ih.2 haA
        · have haM : a ∈ W' \ A := Finset.mem_sdiff.mpr ⟨hstep.1, haA⟩
          exact (ih.1 haM).tail ⟨haM, hb, hstep.2.2⟩
      · intro hbA
        by_cases haA : a ∈ A
        · exact ih.2 haA
        · have haM : a ∈ W' \ A := Finset.mem_sdiff.mpr ⟨hstep.1, haA⟩
          have hac₀ : a = c₀ := hbdry a (Finset.mem_filter.mpr ⟨haM, b, hbA, hstep.2.2.symm⟩)
          rw [← hac₀]
          exact ih.1 haM
  exact (hgen hreach).1 hv

/-- Finding an induced `P_3` (`y — x — z`, `y ≁ z`) in a connected non-clique `W`. -/
private lemma exists_cherry_of_non_clique {W : Finset V}
    (hconn : ∀ u ∈ W, ∀ v ∈ W, ReachIn G W u v)
    (hnotcl : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ ¬ G.Adj y z := by
  obtain ⟨a, ha, b, hb, hab, hnab⟩ := hnotcl
  -- Induct on ReachIn G W a b: along any walk from a to b, find the first step exiting N(a) ∪ {a}
  have hstep_find : ∀ {v : V}, ReachIn G W a v → v ∈ W → v ≠ a → ¬ G.Adj a v →
      ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ ¬ G.Adj y z := by
    intro v hr
    induction hr with
    | refl => intro _ hne; exact False.elim (hne rfl)
    | @tail u w hru hstep ih =>
      intro hw hwa hnaw
      by_cases hua : u = a
      · subst hua; exact False.elim (hnaw hstep.2.2)
      · by_cases hau : G.Adj a u
        · exact ⟨u, hstep.1, a, ha, w, hw, hwa.symm, hau.symm, hstep.2.2, hnaw⟩
        · exact ih hstep.1 hua hau
  exact hstep_find (hconn a ha b hb) hb hab.symm hnab

/-- Brooks' theorem for connected subgraphs `W` of max degree `≤ r` (`r ≥ 3`). -/
private lemma brooks_connected {r : ℕ} (hr : 3 ≤ r) {W : Finset V}
    (hconn : ∀ u ∈ W, ∀ v ∈ W, ReachIn G W u v)
    (hdeg : ∀ v ∈ W, degIn G W v ≤ r)
    (hnotcl : ¬ (W.card = r + 1 ∧ ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.Adj u v)) :
    ColorableOn G r W := by
  by_cases hWemp : W = ∅
  · subst hWemp
    exact ⟨fun _ => ⟨0, by omega⟩, by intro u hu; simp at hu⟩
  by_cases hnonreg : ∃ u ∈ W, degIn G W u < r
  · -- Subcase 1: not r-regular -> peel_extend with F = ∅
    obtain ⟨u₀, hu₀, hdu₀⟩ := hnonreg
    obtain ⟨c, _, hcprop⟩ := peel_extend G ∅ (fun _ => (⟨0, by omega⟩ : Fin r)) (by intro a ha; simp at ha)
      W.card W rfl (Finset.disjoint_empty_right W)
      (by simpa using hdeg)
      (fun v hv => ⟨u₀, hu₀, hconn v hv u₀ hu₀, by simpa using hdu₀⟩)
    exact ⟨c, by simpa using hcprop⟩
  · -- Subcase 2: every vertex in W has degree r
    push Not at hnonreg
    have hreg : ∀ v ∈ W, degIn G W v = r := fun v hv => le_antisymm (hdeg v hv) (hnonreg v hv)
    -- Subcase 2a: W has a cut-vertex
    by_cases hcut : ∃ v ∈ W, ∃ a ∈ W.erase v, ∃ b ∈ W.erase v, ¬ ReachIn G (W.erase v) a b
    · obtain ⟨v, hv, a, ha, b, hb, hnab⟩ := hcut
      let C₁ := (W.erase v).filter (fun u => ReachIn G (W.erase v) a u)
      let C₂ := (W.erase v) \ C₁
      have haC₁ : a ∈ C₁ := Finset.mem_filter.mpr ⟨ha, .refl⟩
      have hbC₂ : b ∈ C₂ := Finset.mem_sdiff.mpr ⟨hb, fun h => hnab (Finset.mem_filter.mp h).2⟩
      have hno_edge : ∀ u ∈ C₁, ∀ w ∈ C₂, ¬ G.Adj u w := by
        intro u hu w hw hadj
        have hu' := Finset.mem_filter.mp hu
        have hw' := Finset.mem_sdiff.mp hw
        exact hw'.2 (Finset.mem_filter.mpr ⟨hw'.1, hu'.2.tail ⟨hu'.1, hw'.1, hadj⟩⟩)
      -- Both W₁ = insert v C₁ and W₂ = insert v C₂ have deg(v) < r and every vertex reaches v!
      have hv_adj_C₁ : ∃ u ∈ C₁, G.Adj v u := by
        rcases reachIn_erase_or_adj G (Finset.mem_of_mem_erase ha) (Finset.mem_erase.mp ha).1
            (hconn a (Finset.mem_of_mem_erase ha) v hv) with ⟨hcontra, _⟩ | ⟨w, hw, hrw, hadj⟩
        · exact False.elim (hcontra rfl)
        · exact ⟨w, Finset.mem_filter.mpr ⟨hw, hrw⟩, hadj.symm⟩
      have hv_adj_C₂ : ∃ w ∈ C₂, G.Adj v w := by
        rcases reachIn_erase_or_adj G (Finset.mem_of_mem_erase hb) (Finset.mem_erase.mp hb).1
            (hconn b (Finset.mem_of_mem_erase hb) v hv) with ⟨hcontra, _⟩ | ⟨w, hw, hrw, hadj⟩
        · exact False.elim (hcontra rfl)
        · refine ⟨w, Finset.mem_sdiff.mpr ⟨hw, fun h => ?_⟩, hadj.symm⟩
          exact hnab ((Finset.mem_filter.mp h).2.trans (reachIn_symm G hrw))
      let W₁ := insert v C₁
      let W₂ := insert v C₂
      have hW₁_sub : W₁ ⊆ W := Finset.insert_subset hv ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
      have hW₂_sub : W₂ ⊆ W := Finset.insert_subset hv (Finset.sdiff_subset.trans (Finset.erase_subset _ _))
      have hdeg_v1 : degIn G W₁ v < r := by
        obtain ⟨w, hwC₂, hvw⟩ := hv_adj_C₂
        have hwW : w ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hwC₂).1
        have hw_not_W₁ : w ∉ W₁ := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hwC₁
          · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hwC₂).1).1 rfl
          · exact (Finset.mem_sdiff.mp hwC₂).2 hwC₁
        have hsub : W₁ ⊆ W.erase w := Finset.subset_erase.mpr ⟨hW₁_sub, hw_not_W₁⟩
        have hdrop := degIn_erase_adj G hwW hvw
        have h1 := degIn_mono G hsub v
        have h2 := hreg v hv
        omega
      have hdeg_v2 : degIn G W₂ v < r := by
        obtain ⟨u, huC₁, hvu⟩ := hv_adj_C₁
        have huW : u ∈ W := Finset.mem_of_mem_erase (Finset.mem_filter.mp huC₁).1
        have hu_not_W₂ : u ∉ W₂ := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | huC₂
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp huC₁).1).1 rfl
          · exact (Finset.mem_sdiff.mp huC₂).2 huC₁
        have hsub : W₂ ⊆ W.erase u := Finset.subset_erase.mpr ⟨hW₂_sub, hu_not_W₂⟩
        have hdrop := degIn_erase_adj G huW hvu
        have h1 := degIn_mono G hsub v
        have h2 := hreg v hv
        omega
      have hreach1 : ∀ u ∈ W₁, ReachIn G W₁ u v := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huC₁
        · exact .refl
        · obtain ⟨w, hwC₁, hvw⟩ := hv_adj_C₁
          have h1 : ReachIn G (W.erase v) u w :=
            (reachIn_symm G (Finset.mem_filter.mp huC₁).2).trans (Finset.mem_filter.mp hwC₁).2
          have hsub_C₁ : ∀ {x y : V}, x ∈ C₁ → ReachIn G (W.erase v) x y → ReachIn G W₁ x y := by
            intro x y hx hr
            induction hr with
            | refl => exact .refl
            | @tail p q hrp hstep ih =>
              have hpC₁ : p ∈ C₁ := Finset.mem_filter.mpr ⟨hstep.1, (Finset.mem_filter.mp hx).2.trans hrp⟩
              have hqC₁ : q ∈ C₁ := Finset.mem_filter.mpr ⟨hstep.2.1, (Finset.mem_filter.mp hpC₁).2.tail hstep⟩
              exact ih.tail ⟨Finset.mem_insert_of_mem hpC₁, Finset.mem_insert_of_mem hqC₁, hstep.2.2⟩
          exact (hsub_C₁ huC₁ h1).tail ⟨Finset.mem_insert_of_mem hwC₁, Finset.mem_insert_self v _, hvw.symm⟩
      have hreach2 : ∀ u ∈ W₂, ReachIn G W₂ u v := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huC₂
        · exact .refl
        · have huE := (Finset.mem_sdiff.mp huC₂).1
          rcases reachIn_erase_or_adj G (Finset.mem_of_mem_erase huE) (Finset.mem_erase.mp huE).1
              (hconn u (Finset.mem_of_mem_erase huE) v hv) with ⟨hcontra, _⟩ | ⟨w, hwE, hrw, hadj⟩
          · exact False.elim (hcontra rfl)
          · have hstay : ∀ {p : V}, ReachIn G (W.erase v) u p → p ∈ C₂ ∧ ReachIn G W₂ u p := by
              intro p hr
              induction hr with
              | refl => exact ⟨huC₂, .refl⟩
              | @tail x y hrx hstep ih =>
                have hyC₂ : y ∈ C₂ := Finset.mem_sdiff.mpr ⟨hstep.2.1, fun hyC₁ =>
                  hno_edge y hyC₁ x ih.1 hstep.2.2.symm⟩
                exact ⟨hyC₂, ih.2.tail ⟨Finset.mem_insert_of_mem ih.1, Finset.mem_insert_of_mem hyC₂, hstep.2.2⟩⟩
            have hres := hstay hrw
            exact hres.2.tail ⟨Finset.mem_insert_of_mem hres.1, Finset.mem_insert_self v _, hadj⟩
      obtain ⟨c₁, _, hc₁⟩ := peel_extend G ∅ (fun _ => (⟨0, by omega⟩ : Fin r)) (by intro x hx; simp at hx)
        W₁.card W₁ rfl (Finset.disjoint_empty_right W₁)
        (fun u hu => by simpa using (degIn_mono G hW₁_sub u).trans (hdeg u (hW₁_sub hu)))
        (fun u hu => ⟨v, Finset.mem_insert_self v _, hreach1 u hu, by simpa using hdeg_v1⟩)
      obtain ⟨c₂, _, hc₂⟩ := peel_extend G ∅ (fun _ => (⟨0, by omega⟩ : Fin r)) (by intro x hx; simp at hx)
        W₂.card W₂ rfl (Finset.disjoint_empty_right W₂)
        (fun u hu => by simpa using (degIn_mono G hW₂_sub u).trans (hdeg u (hW₂_sub hu)))
        (fun u hu => ⟨v, Finset.mem_insert_self v _, hreach2 u hu, by simpa using hdeg_v2⟩)
      simp only [Finset.union_empty] at hc₁ hc₂
      let σ : Equiv.Perm (Fin r) := Equiv.swap (c₂ v) (c₁ v)
      let c : V → Fin r := fun u => if u ∈ W₁ then c₁ u else σ (c₂ u)
      refine ⟨c, ?_⟩
      intro x hx y hy hadj
      have hmem_split : ∀ u ∈ W, u ∈ W₁ ∨ u ∈ C₂ := by
        intro u hu
        by_cases huv : u = v
        · exact Or.inl (huv ▸ Finset.mem_insert_self v _)
        · by_cases huC₁ : u ∈ C₁
          · exact Or.inl (Finset.mem_insert_of_mem huC₁)
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huv, hu⟩, huC₁⟩)
      have hW₂_agree : ∀ u ∈ W₂, c u = σ (c₂ u) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huC₂
        · simp [c, W₁, σ]
        · have hnot : u ∉ W₁ := by
            intro hm
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp huC₂).1).1 rfl
            · exact (Finset.mem_sdiff.mp huC₂).2 hm'
          simp [c, hnot]
      rcases hmem_split x hx with hx1 | hx2 <;> rcases hmem_split y hy with hy1 | hy2
      · simp only [c, hx1, hy1, ↓reduceIte]
        exact hc₁ x hx1 y hy1 hadj
      · rcases Finset.mem_insert.mp hx1 with rfl | hxC₁
        · rw [hW₂_agree x (Finset.mem_insert_self x _), hW₂_agree y (Finset.mem_insert_of_mem hy2)]
          exact fun h => hc₂ x (Finset.mem_insert_self x _) y (Finset.mem_insert_of_mem hy2) hadj (σ.injective h)
        · exact False.elim (hno_edge x hxC₁ y hy2 hadj)
      · rcases Finset.mem_insert.mp hy1 with rfl | hyC₁
        · rw [hW₂_agree x (Finset.mem_insert_of_mem hx2), hW₂_agree y (Finset.mem_insert_self y _)]
          exact fun h => hc₂ x (Finset.mem_insert_of_mem hx2) y (Finset.mem_insert_self y _) hadj (σ.injective h)
        · exact False.elim (hno_edge y hyC₁ x hx2 hadj.symm)
      · rw [hW₂_agree x (Finset.mem_insert_of_mem hx2), hW₂_agree y (Finset.mem_insert_of_mem hy2)]
        exact fun h => hc₂ x (Finset.mem_insert_of_mem hx2) y (Finset.mem_insert_of_mem hy2) hadj (σ.injective h)
    · -- Subcase 2b: W is 2-connected and r-regular (r ≥ 3) and not a clique of size r + 1
      push Not at hcut
      have h2conn : ∀ v ∈ W, ∀ a ∈ W.erase v, ∀ b ∈ W.erase v, ReachIn G (W.erase v) a b := hcut
      -- Show W is not a clique
      have hnot_clique : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ ¬ G.Adj a b := by
        by_contra hcl
        push Not at hcl
        apply hnotcl
        refine ⟨?_, hcl⟩
        obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hWemp
        have hfil : W.filter (G.Adj v₀) = W.erase v₀ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · intro ⟨hu, hadj⟩; exact ⟨hadj.ne.symm, hu⟩
          · intro ⟨hne, hu⟩; exact ⟨hu, hcl v₀ hv₀ u hu hne.symm⟩
        have hcard := hreg v₀ hv₀
        unfold degIn at hcard
        rw [hfil, Finset.card_erase_of_mem hv₀] at hcard
        have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
        omega
      -- Subcase 2b(i): W is 3-connected
      by_cases h3conn : ∀ y ∈ W, ∀ z ∈ W, ∀ a ∈ (W.erase y).erase z, ∀ b ∈ (W.erase y).erase z,
          ReachIn G ((W.erase y).erase z) a b
      · obtain ⟨x, hx, y, hy, z, hz, hyz, hxy, hxz, hnyz⟩ :=
          exists_cherry_of_non_clique G hconn hnot_clique
        exact color_from_cherry G (by omega) hx hy hz hyz hxy hxz hnyz hdeg (h3conn y hy z hz)
      · -- Subcase 2b(ii): W has a 2-cut {x, w}
        push Not at h3conn
        obtain ⟨x, hx, w, hw, a₀, ha₀, b₀, hb₀, hnab₀⟩ := h3conn
        let W' := W.erase x
        have hW'_conn : ∀ u ∈ W', ∀ v ∈ W', ReachIn G W' u v := h2conn x hx
        have hwx : w ≠ x := by
          intro h; subst h
          have h1 := h2conn w hx a₀ (Finset.mem_of_mem_erase ha₀) b₀ (Finset.mem_of_mem_erase hb₀)
          have heq : (W.erase w).erase w = W.erase w := Finset.erase_idem
          rw [heq] at hnab₀
          exact hnab₀ h1
        have hwW' : w ∈ W' := Finset.mem_erase.mpr ⟨hwx, hw⟩
        -- Family ℬ of nonempty A ⊆ W' with A.card + 1 < W'.card and (bdry G W' A).card = 1
        let ℬ : Finset (Finset V) := W'.powerset.filter (fun A =>
          A.Nonempty ∧ A.card + 1 < W'.card ∧ (bdry G W' A).card = 1)
        have hℬ_ne : ℬ.Nonempty := by
          let C := (W'.erase w).filter (fun u => ReachIn G (W'.erase w) a₀ u)
          have ha₀C : a₀ ∈ C := Finset.mem_filter.mpr ⟨ha₀, .refl⟩
          have hb₀_not_C : b₀ ∉ C := fun h => hnab₀ (Finset.mem_filter.mp h).2
          have hC_sub : C ⊆ W' := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
          have hC_card : C.card + 1 < W'.card := by
            have hsub : insert w (insert b₀ C) ⊆ W' :=
              Finset.insert_subset hwW' (Finset.insert_subset (Finset.mem_of_mem_erase hb₀) hC_sub)
            have hw_not : w ∉ insert b₀ C := by
              intro hm
              rcases Finset.mem_insert.mp hm with rfl | hC
              · exact (Finset.mem_erase.mp hb₀).1 rfl
              · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hC).1).1 rfl
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem hb₀_not_C] at h1
            omega
          have hbdry_C : bdry G W' C = {w} := by
            ext c
            simp only [bdry, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hcW', hcnotC⟩, u, huC, hadj⟩
              by_contra hcw
              have hcE : c ∈ W'.erase w := Finset.mem_erase.mpr ⟨hcw, hcW'⟩
              have huF := Finset.mem_filter.mp huC
              exact hcnotC (Finset.mem_filter.mpr ⟨hcE, huF.2.tail ⟨huF.1, hcE, hadj⟩⟩)
            · intro hcw
              rw [hcw]
              refine ⟨⟨hwW', fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl⟩, ?_⟩
              rcases reachIn_erase_or_adj G (Finset.mem_of_mem_erase ha₀) (Finset.mem_erase.mp ha₀).1
                  (hW'_conn a₀ (Finset.mem_of_mem_erase ha₀) w hwW') with ⟨hcontra, _⟩ | ⟨u, huE, hru, hadj⟩
              · exact False.elim (hcontra rfl)
              · exact ⟨u, Finset.mem_filter.mpr ⟨huE, hru⟩, hadj⟩
          exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC_sub, ⟨a₀, ha₀C⟩, hC_card,
            by rw [hbdry_C]; simp⟩⟩
        -- Helper: every A ∈ ℬ has an edge to x, and if A is minimal in ℬ_sub, deleting y ∈ A keeps A.erase y reaching c
        have hex_edge_x : ∀ A ∈ ℬ, ∀ c : V, bdry G W' A = {c} → ∃ y ∈ A, G.Adj x y := by
          intro A hA c hbc
          have hAf := Finset.mem_filter.mp hA
          obtain ⟨a, haA⟩ := hAf.2.1
          have hAsub : A ⊆ W' := Finset.mem_powerset.mp hAf.1
          have haW : a ∈ W := Finset.mem_of_mem_erase (hAsub haA)
          have hcW' : c ∈ W' \ A := (Finset.mem_filter.mp (hbc ▸ Finset.mem_singleton_self c)).1
          have hcW : c ∈ W := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hcW').1
          have hac : a ≠ c := fun h => (Finset.mem_sdiff.mp hcW').2 (h ▸ haA)
          have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hcW').1).1.symm
          have hreach := h2conn c hcW a (Finset.mem_erase.mpr ⟨hac, haW⟩) x (Finset.mem_erase.mpr ⟨hxc, hx⟩)
          -- Walk from a ∈ A to x ∉ A inside W.erase c must exit A at some step u ∈ A → v ∈ (W.erase c) \ A;
          -- since the only boundary of A in W' is c, v MUST be x!
          have hexit : ∀ {u : V}, ReachIn G (W.erase c) a u → u ∉ A → ∃ y ∈ A, G.Adj x y := by
            intro u hr
            induction hr with
            | refl => intro hnot; exact False.elim (hnot haA)
            | @tail p q hrp hstep ih =>
              intro hqnot
              by_cases hpA : p ∈ A
              · by_cases hqx : q = x
                · subst hqx; exact ⟨p, hpA, hstep.2.2.symm⟩
                · have hqW' : q ∈ W' := Finset.mem_erase.mpr ⟨hqx, Finset.mem_of_mem_erase hstep.2.1⟩
                  have hqbdry : q ∈ bdry G W' A :=
                    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqW', hqnot⟩, p, hpA, hstep.2.2⟩
                  rw [hbc, Finset.mem_singleton] at hqbdry
                  exact False.elim ((Finset.mem_erase.mp hstep.2.1).1 hqbdry)
              · exact ih hpA
          exact hexit hreach (fun hxA => (Finset.mem_erase.mp (hAsub hxA)).1 rfl)
        -- Pick A₁ ∈ ℬ of minimum cardinality
        obtain ⟨A₁, hA₁, hA₁_min⟩ := Finset.exists_min_image ℬ Finset.card hℬ_ne
        have hA₁f := Finset.mem_filter.mp hA₁
        have hA₁_sub : A₁ ⊆ W' := Finset.mem_powerset.mp hA₁f.1
        obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hA₁f.2.2.2
        have hc₁_mem : c₁ ∈ W' \ A₁ := (Finset.mem_filter.mp (hc₁_eq ▸ Finset.mem_singleton_self c₁)).1
        -- U = (W' \ A₁).erase c₁ is nonempty and in ℬ
        let U := (W' \ A₁).erase c₁
        have hU_sub : U ⊆ W' := (Finset.erase_subset _ _).trans Finset.sdiff_subset
        have hU_ne : U.Nonempty := by
          have hcard_sd : (W' \ A₁).card = W'.card - A₁.card := Finset.card_sdiff_of_subset hA₁_sub
          have hcard_U : U.card = (W' \ A₁).card - 1 := Finset.card_erase_of_mem hc₁_mem
          have := hA₁f.2.2.1
          exact Finset.card_pos.mp (by omega)
        have hU_card : U.card + 1 < W'.card := by
          have hcard_sd : (W' \ A₁).card = W'.card - A₁.card := Finset.card_sdiff_of_subset hA₁_sub
          have hcard_U : U.card = (W' \ A₁).card - 1 := Finset.card_erase_of_mem hc₁_mem
          have hA₁_pos : 1 ≤ A₁.card := Finset.card_pos.mpr hA₁f.2.1
          have hle : A₁.card ≤ W'.card := Finset.card_le_card hA₁_sub
          omega
        have hU_bdry : bdry G W' U = {c₁} := by
          ext c
          simp only [bdry, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hcW', hcnotU⟩, u, huU, hadj⟩
            by_contra hcc₁
            have hcA₁ : c ∈ A₁ := by
              by_contra hnot
              exact hcnotU (Finset.mem_erase.mpr ⟨hcc₁, Finset.mem_sdiff.mpr ⟨hcW', hnot⟩⟩)
            have hu_sdiff : u ∈ W' \ A₁ := Finset.mem_of_mem_erase huU
            have hubdry : u ∈ bdry G W' A₁ := Finset.mem_filter.mpr ⟨hu_sdiff, c, hcA₁, hadj.symm⟩
            rw [hc₁_eq, Finset.mem_singleton] at hubdry
            exact (Finset.mem_erase.mp huU).1 hubdry
          · intro hcc₁
            rw [hcc₁]
            refine ⟨⟨(Finset.mem_sdiff.mp hc₁_mem).1, fun h => (Finset.mem_erase.mp h).1 rfl⟩, ?_⟩
            obtain ⟨u₀, hu₀U⟩ := hU_ne
            have hu₀W' := hU_sub hu₀U
            have hu₀c₁ := (Finset.mem_erase.mp hu₀U).1
            -- Walk from u₀ ∈ U to c₁ in W' must exit U; any exit into A₁ would put u in bdry A₁ = {c₁}, impossible!
            have hexit : ∀ {q : V}, ReachIn G W' u₀ q → q ∉ U → ∃ u ∈ U, G.Adj u c₁ := by
              intro q hr
              induction hr with
              | refl => intro hnot; exact False.elim (hnot hu₀U)
              | @tail p q' hrp hstep ih =>
                intro hqnot
                by_cases hpU : p ∈ U
                · by_cases hqc₁ : q' = c₁
                  · subst hqc₁; exact ⟨p, hpU, hstep.2.2⟩
                  · have hqA₁ : q' ∈ A₁ := by
                      by_contra hnot
                      exact hqnot (Finset.mem_erase.mpr ⟨hqc₁, Finset.mem_sdiff.mpr ⟨hstep.2.1, hnot⟩⟩)
                    have hpbdry : p ∈ bdry G W' A₁ :=
                      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hpU, q', hqA₁, hstep.2.2.symm⟩
                    rw [hc₁_eq, Finset.mem_singleton] at hpbdry
                    exact False.elim ((Finset.mem_erase.mp hpU).1 hpbdry)
                · exact ih hpU
            exact hexit (hW'_conn u₀ hu₀W' c₁ (Finset.mem_sdiff.mp hc₁_mem).1)
              (fun h => (Finset.mem_erase.mp h).1 rfl)
        have hU_mem : U ∈ ℬ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU_sub, hU_ne, hU_card,
          by rw [hU_bdry]; simp⟩
        -- Pick A₂ ∈ ℬ with A₂ ⊆ U of minimum cardinality
        let ℬ₂ := ℬ.filter (fun A => A ⊆ U)
        have hℬ₂_ne : ℬ₂.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨hU_mem, Finset.Subset.refl U⟩⟩
        obtain ⟨A₂, hA₂_in, hA₂_min⟩ := Finset.exists_min_image ℬ₂ Finset.card hℬ₂_ne
        have hA₂ : A₂ ∈ ℬ := (Finset.mem_filter.mp hA₂_in).1
        have hA₂_sub_U : A₂ ⊆ U := (Finset.mem_filter.mp hA₂_in).2
        have hA₂f := Finset.mem_filter.mp hA₂
        have hA₂_sub : A₂ ⊆ W' := Finset.mem_powerset.mp hA₂f.1
        obtain ⟨c₂, hc₂_eq⟩ := Finset.card_eq_one.mp hA₂f.2.2.2
        have hc₂_mem : c₂ ∈ W' \ A₂ := (Finset.mem_filter.mp (hc₂_eq ▸ Finset.mem_singleton_self c₂)).1
        -- Neighbors y ∈ A₁, z ∈ A₂ of x
        obtain ⟨y, hyA₁, hxy⟩ := hex_edge_x A₁ hA₁ c₁ hc₁_eq
        obtain ⟨z, hzA₂, hxz⟩ := hex_edge_x A₂ hA₂ c₂ hc₂_eq
        have hyW : y ∈ W := Finset.mem_of_mem_erase (hA₁_sub hyA₁)
        have hzW : z ∈ W := Finset.mem_of_mem_erase (hA₂_sub hzA₂)
        have hzU : z ∈ U := hA₂_sub_U hzA₂
        have hyz : y ≠ z := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hzU)).2 (h ▸ hyA₁)
        have hnyz : ¬ G.Adj y z := by
          intro hadj
          have hz_bdry : z ∈ bdry G W' A₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hzU, y, hyA₁, hadj⟩
          rw [hc₁_eq, Finset.mem_singleton] at hz_bdry
          exact (Finset.mem_erase.mp hzU).1 hz_bdry
        -- Claim 3 (generic for minimal A with boundary {c}): every a ∈ A.erase t reaches c inside insert c (A.erase t)
        have hreach_bdry : ∀ (A : Finset V) (c t : V),
            A ∈ ℬ → bdry G W' A = {c} → t ∈ A →
            (∀ B ∈ ℬ, B ⊆ A → A.card ≤ B.card) →
            ∀ a ∈ A.erase t, ReachIn G (insert c (A.erase t)) a c := by
          intro A c t hA hbc ht hmin a ha
          by_contra hno
          let B := (A.erase t).filter (fun u => ReachIn G (A.erase t) a u)
          have haB : a ∈ B := Finset.mem_filter.mpr ⟨ha, .refl⟩
          have hB_sub_A : B ⊆ A := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
          have hB_sub_W' : B ⊆ W' := hB_sub_A.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
          have hB_lt : B.card < A.card := by
            have h1 : B.card ≤ (A.erase t).card := Finset.card_le_card (Finset.filter_subset _ _)
            have h2 := Finset.card_erase_add_one ht
            omega
          have hB_card : B.card + 1 < W'.card := by
            have := (Finset.mem_filter.mp hA).2.2.1; omega
          have hB_bdry_sub : bdry G W' B ⊆ {t} := by
            intro q hq
            rw [Finset.mem_singleton]
            have hqf := Finset.mem_filter.mp hq
            obtain ⟨u, huB, hadj⟩ := hqf.2
            have huE := (Finset.mem_filter.mp huB).1
            have hru := (Finset.mem_filter.mp huB).2
            by_contra hqt
            by_cases hqA : q ∈ A
            · have hqE : q ∈ A.erase t := Finset.mem_erase.mpr ⟨hqt, hqA⟩
              exact (Finset.mem_sdiff.mp hqf.1).2 (Finset.mem_filter.mpr ⟨hqE, hru.tail ⟨huE, hqE, hadj⟩⟩)
            · have hq_bdryA : q ∈ bdry G W' A :=
                Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hqf.1).1, hqA⟩,
                  u, hB_sub_A huB, hadj⟩
              rw [hbc, Finset.mem_singleton] at hq_bdryA
              subst hq_bdryA
              have hreach_u : ReachIn G (insert q (A.erase t)) a u :=
                reachIn_mono G (Finset.subset_insert q _) hru
              exact hno (hreach_u.tail ⟨Finset.mem_insert_of_mem huE, Finset.mem_insert_self q _, hadj⟩)
          have hB_bdry_ne : (bdry G W' B).Nonempty := by
            have htW' := (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) ht
            have hexit : ∀ {q : V}, ReachIn G W' a q → q ∉ B → (bdry G W' B).Nonempty := by
              intro q hr
              induction hr with
              | refl => intro hnot; exact False.elim (hnot haB)
              | @tail p q' hrp hstep ih =>
                intro hqnot
                by_cases hpB : p ∈ B
                · exact ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hstep.2.1, hqnot⟩, p, hpB, hstep.2.2⟩⟩
                · exact ih hpB
            exact hexit (hW'_conn a (hB_sub_W' haB) t htW')
              (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)
          have hB_bdry_eq : bdry G W' B = {t} :=
            Finset.Subset.antisymm hB_bdry_sub (Finset.singleton_subset_iff.mpr (by
              obtain ⟨q, hq⟩ := hB_bdry_ne
              have := Finset.mem_singleton.mp (hB_bdry_sub hq)
              rwa [← this]))
          have hB_mem : B ∈ ℬ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB_sub_W',
            ⟨a, haB⟩, hB_card, by rw [hB_bdry_eq]; simp⟩
          have hge := hmin B hB_mem hB_sub_A
          omega
        have hreach1 := hreach_bdry A₁ c₁ y hA₁ hc₁_eq hyA₁ (fun B hB _ => hA₁_min B hB)
        have hreach2 := hreach_bdry A₂ c₂ z hA₂ hc₂_eq hzA₂
          (fun B hB hBA₂ => hA₂_min B (Finset.mem_filter.mpr ⟨hB, hBA₂.trans hA₂_sub_U⟩))
        -- Claim 4: (W.erase y).erase z is connected!
        let W₀ := (W.erase y).erase z
        have hM_sub : (W' \ A₁) \ A₂ ⊆ W₀ := by
          intro u hu
          have h1 := Finset.mem_sdiff.mp hu
          have h2 := Finset.mem_sdiff.mp h1.1
          have huy : u ≠ y := fun h => h2.2 (h ▸ hyA₁)
          have huz : u ≠ z := fun h => h1.2 (h ▸ hzA₂)
          exact Finset.mem_erase.mpr ⟨huz, Finset.mem_erase.mpr ⟨huy, Finset.mem_of_mem_erase h2.1⟩⟩
        have hc₁_in_M : c₁ ∈ (W' \ A₁) \ A₂ :=
          Finset.mem_sdiff.mpr ⟨hc₁_mem, fun h => (Finset.mem_erase.mp (hA₂_sub_U h)).1 rfl⟩
        have hc₂_in_M : c₂ ∈ (W' \ A₁) \ A₂ := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hc₂_mem).1, ?_⟩,
            (Finset.mem_sdiff.mp hc₂_mem).2⟩
          intro hc₂A₁
          obtain ⟨a₂, ha₂A₂, hadj⟩ := (Finset.mem_filter.mp (hc₂_eq ▸ Finset.mem_singleton_self c₂)).2
          have ha₂U := hA₂_sub_U ha₂A₂
          have ha₂_bdry : a₂ ∈ bdry G W' A₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ha₂U, c₂, hc₂A₁, hadj.symm⟩
          rw [hc₁_eq, Finset.mem_singleton] at ha₂_bdry
          exact (Finset.mem_erase.mp ha₂U).1 ha₂_bdry
        have hM_reach : ∀ u ∈ (W' \ A₁) \ A₂, ReachIn G W₀ u c₁ := by
          intro u hu
          have hu1 := (Finset.mem_sdiff.mp hu).1
          have hr1 : ReachIn G (W' \ A₁) u c₁ :=
            shortcut_outside G hc₁_mem (fun v hv => Finset.mem_singleton.mp (hc₁_eq ▸ hv)) hu1 hc₁_mem
              (hW'_conn u (Finset.mem_sdiff.mp hu1).1 c₁ (Finset.mem_sdiff.mp hc₁_mem).1)
          have hbdry2_sub : ∀ v ∈ bdry G (W' \ A₁) A₂, v = c₂ := by
            intro v hv
            have hvf := Finset.mem_filter.mp hv
            have hvW' : v ∈ W' \ A₂ := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvf.1).1).1,
              (Finset.mem_sdiff.mp hvf.1).2⟩
            exact Finset.mem_singleton.mp (hc₂_eq ▸ Finset.mem_filter.mpr ⟨hvW', hvf.2⟩)
          have hr2 : ReachIn G ((W' \ A₁) \ A₂) u c₁ :=
            shortcut_outside G hc₂_in_M hbdry2_sub hu hc₁_in_M hr1
          exact reachIn_mono G hM_sub hr2
        have hW'_reach : ∀ u ∈ W₀, u ≠ x → ReachIn G W₀ u c₁ := by
          intro u hu hux
          have huW' : u ∈ W' := Finset.mem_erase.mpr ⟨hux,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)⟩
          have huy : u ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
          have huz : u ≠ z := (Finset.mem_erase.mp hu).1
          by_cases huA₁ : u ∈ A₁
          · have hsub : insert c₁ (A₁.erase y) ⊆ W₀ := by
              intro a ha
              rcases Finset.mem_insert.mp ha with rfl | ha'
              · exact hM_sub hc₁_in_M
              · have hay := (Finset.mem_erase.mp ha').1
                have haA₁ := Finset.mem_of_mem_erase ha'
                have haz : a ≠ z := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hzU)).2 (h ▸ haA₁)
                exact Finset.mem_erase.mpr ⟨haz, Finset.mem_erase.mpr ⟨hay, Finset.mem_of_mem_erase (hA₁_sub haA₁)⟩⟩
            exact reachIn_mono G hsub (hreach1 u (Finset.mem_erase.mpr ⟨huy, huA₁⟩))
          · by_cases huA₂ : u ∈ A₂
            · have hsub : insert c₂ (A₂.erase z) ⊆ W₀ := by
                intro a ha
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact hM_sub hc₂_in_M
                · have haz := (Finset.mem_erase.mp ha').1
                  have haA₂ := Finset.mem_of_mem_erase ha'
                  have hay : a ≠ y := fun h => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hA₂_sub_U haA₂))).2 (h ▸ hyA₁)
                  exact Finset.mem_erase.mpr ⟨haz, Finset.mem_erase.mpr ⟨hay, Finset.mem_of_mem_erase (hA₂_sub haA₂)⟩⟩
              exact (reachIn_mono G hsub (hreach2 u (Finset.mem_erase.mpr ⟨huz, huA₂⟩))).trans
                (hM_reach c₂ hc₂_in_M)
            · exact hM_reach u (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huW', huA₁⟩, huA₂⟩)
        -- x has deg_W(x) = r ≥ 3, so x has a third neighbor w₀ ∈ W₀ \ {x}
        have hx_reach : ReachIn G W₀ x c₁ := by
          have hcard_nx : (W.filter (G.Adj x)).card = r := hreg x hx
          have hsub_ne : ¬ W.filter (G.Adj x) ⊆ {y, z} := by
            intro hsub
            have h1 := Finset.card_le_card hsub
            have h2 : ({y, z} : Finset V).card ≤ 2 := Finset.card_le_two
            omega
          rw [Finset.not_subset] at hsub_ne
          obtain ⟨w₀, hw₀, hw₀not⟩ := hsub_ne
          have hw₀f := Finset.mem_filter.mp hw₀
          have hw₀y : w₀ ≠ y := by intro h; subst h; exact hw₀not (by simp)
          have hw₀z : w₀ ≠ z := by intro h; subst h; exact hw₀not (by simp)
          have hw₀x : w₀ ≠ x := hw₀f.2.ne.symm
          have hw₀W₀ : w₀ ∈ W₀ := Finset.mem_erase.mpr ⟨hw₀z, Finset.mem_erase.mpr ⟨hw₀y, hw₀f.1⟩⟩
          have hxW₀ : x ∈ W₀ := Finset.mem_erase.mpr ⟨hxz.ne, Finset.mem_erase.mpr ⟨hxy.ne, hx⟩⟩
          exact (Relation.ReflTransGen.single ⟨hxW₀, hw₀W₀, hw₀f.2⟩).trans (hW'_reach w₀ hw₀W₀ hw₀x)
        have hW₀_conn : ∀ u ∈ W₀, ∀ v ∈ W₀, ReachIn G W₀ u v := by
          intro u hu v hv
          have huc : ReachIn G W₀ u c₁ := by
            by_cases hux : u = x
            · subst hux; exact hx_reach
            · exact hW'_reach u hu hux
          have hvc : ReachIn G W₀ v c₁ := by
            by_cases hvx : v = x
            · subst hvx; exact hx_reach
            · exact hW'_reach v hv hvx
          exact huc.trans (reachIn_symm G hvc)
        exact color_from_cherry G (by omega) hx hyW hzW hyz hxy hxz hnyz hdeg hW₀_conn

/-- Brooks' theorem on all of `V`: if `G` is `r`-regular (`r ≥ 3`) and has no clique of size `r + 1`,
then `G` is `r`-colorable. -/
private lemma brooks_regular {r : ℕ} (hr : 3 ≤ r)
    (hreg : ∀ v : V, degIn G Finset.univ v = r)
    (hnocl : ∀ S : Finset V, S.card = r + 1 → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v) :
    ColorableOn G r Finset.univ := by
  -- Color every connected component independently
  let comp (v : V) : Finset V := Finset.univ.filter (fun u => ReachIn G Finset.univ v u)
  have hcomp_eq : ∀ u v : V, ReachIn G Finset.univ u v → comp u = comp v := by
    intro u v huv
    ext w
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (reachIn_symm G huv).trans h, fun h => huv.trans h⟩
  have hcomp_col : ∀ v : V, ColorableOn G r (comp v) := by
    intro v
    apply brooks_connected G hr
    · intro a ha b hb
      have h1 : ReachIn G Finset.univ a b :=
        (reachIn_symm G (Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2
      have hstay : ∀ {x y : V}, x ∈ comp v → ReachIn G Finset.univ x y → ReachIn G (comp v) x y := by
        intro x y hx hxy
        induction hxy with
        | refl => exact .refl
        | @tail p q hrp hstep ih =>
          have hp : p ∈ comp v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hrp⟩
          have hq : q ∈ comp v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.tail hstep⟩
          exact ih.tail ⟨hp, hq, hstep.2.2⟩
      exact hstay ha h1
    · intro u _
      exact (degIn_mono G (Finset.subset_univ _) u).trans (hreg u).le
    · intro ⟨hcard, hcl⟩
      obtain ⟨a, ha, b, hb, hab, hnab⟩ := hnocl (comp v) hcard
      exact hnab (hcl a ha b hb hab)
  choose col hcol using hcomp_col
  let colOf (C : Finset V) : V → Fin r :=
    if h : ∃ v : V, comp v = C then col h.choose else fun _ => ⟨0, by omega⟩
  refine ⟨fun u => colOf (comp u) u, ?_⟩
  intro u _ v _ hadj
  have hreach : ReachIn G Finset.univ u v :=
    Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, hadj⟩
  have hceq : comp u = comp v := hcomp_eq u v hreach
  dsimp only
  rw [← hceq]
  have hex : ∃ w : V, comp w = comp u := ⟨u, rfl⟩
  dsimp only [colOf]
  rw [dif_pos hex]
  have hu : u ∈ comp hex.choose := by rw [hex.choose_spec]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hv : v ∈ comp hex.choose := by rw [hex.choose_spec]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩
  exact hcol hex.choose u hu v hv hadj

end Brooks

theorem solve : OMA.R_Erdos617_erdos_617_R3.H1 := by
  classical
  intro r hr V _ _ hcard adj hreg
  let G : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ adj s(u, v) = true
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hdegG : ∀ x : V, degIn G Finset.univ x = r := by
    intro x
    unfold degIn
    have hfil : Finset.univ.filter (G.Adj x) =
        (Finset.univ.erase x).filter (fun y => adj s(x, y) = true) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, G]
      constructor
      · intro ⟨hne, h⟩; exact ⟨hne.symm, h⟩
      · intro ⟨hne, h⟩; exact ⟨hne.symm, h⟩
    rw [hfil]
    exact hreg x
  by_cases hcl : ∃ S : Finset V, S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v
  · obtain ⟨S, hScard, hScl⟩ := hcl
    exact ⟨S, true, hScard, fun u hu v hv huv => (hScl u hu v hv huv).2⟩
  · push Not at hcl
    obtain ⟨c, hc⟩ := brooks_regular G hr hdegG hcl
    -- Pigeonhole: ∑ k : Fin r, (univ.filter (c · = k)).card = r^2 + 1 > r * r
    have hsum : ∑ k : Fin r, (Finset.univ.filter (fun v : V => c v = k)).card = r ^ 2 + 1 := by
      rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)]
      simpa using hcard
    have hex_big : ∃ k : Fin r, r + 1 ≤ (Finset.univ.filter (fun v : V => c v = k)).card := by
      by_contra hle
      push Not at hle
      have h1 : ∑ k : Fin r, (Finset.univ.filter (fun v : V => c v = k)).card ≤
          ∑ _k : Fin r, r := Finset.sum_le_sum (fun k _ => by have := hle k; omega)
      simp at h1
      rw [hsum] at h1
      nlinarith
    obtain ⟨k, hk⟩ := hex_big
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk
    refine ⟨S, false, hScard, fun u hu v hv huv => ?_⟩
    have hcu : c u = k := (Finset.mem_filter.mp (hSsub hu)).2
    have hcv : c v = k := (Finset.mem_filter.mp (hSsub hv)).2
    have hnotadj : ¬ G.Adj u v := fun hadj => hc u (Finset.mem_univ _) v (Finset.mem_univ _) hadj (hcu.trans hcv.symm)
    cases hval : adj s(u, v)
    · rfl
    · exact False.elim (hnotadj ⟨huv, hval⟩)

end OMA.P_Erdos617_erdos_617_R3_H1

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R3.H1 :=
  OMA.P_Erdos617_erdos_617_R3_H1.solve
