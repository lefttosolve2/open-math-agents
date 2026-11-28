import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3
import Mathlib

/-!
The endpoint graph and reversal argument follow the reduction discussion in PR
#37679 and Salofe's PR #40778. We use Mathlib's extremal Turán graph to obtain
the clique bound directly. Truncating the progression at one period keeps its
endpoints distinct for every positive step, including in characteristic two.
-/

open Finset SimpleGraph

private theorem clique_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∃ C : Finset V, G.IsClique C ∧ Fintype.card V ^ 2 ≤
      C.card * (univ.filter fun u : V × V => ¬G.Adj u.1 u.2).card := by
  classical
  obtain ⟨C, hC, hcard⟩ := G.exists_isNClique_cliqueNum
  refine ⟨C, hC, ?_⟩
  have cf : G.CliqueFree (G.cliqueNum + 1) := by
    intro s hs
    have hle := hs.isClique.card_le_cliqueNum
    have := hs.card_eq
    omega
  cases h : G.cliqueNum with
  | zero =>
    rw [h, zero_add, cliqueFree_one] at cf
    letI := cf
    simp
  | succ r =>
    obtain ⟨H, _, hH⟩ := exists_isTuranMaximal (V := V) (Nat.succ_pos r)
    rw [h] at cf
    have he := hH.2 cf
    rw [((isTuranMaximal_iff_nonempty_iso_turanGraph (Nat.succ_pos r)).mp hH).some.card_edgeFinset_eq] at he
    have est := (Nat.mul_le_mul_left (2 * (r+1)) he).trans mul_card_edgeFinset_turanGraph_le
    simp only [Nat.add_sub_cancel] at est
    let e : {u : V × V // G.Adj u.1 u.2} ≃ G.Dart :=
      ⟨fun u => ⟨u.val, u.property⟩, fun d => ⟨d.toProd, d.adj⟩,
       fun _ => rfl, fun _ => rfl⟩
    have total := card_filter_add_card_filter_not (s := univ)
      (fun u : V × V => G.Adj u.1 u.2)
    rw [← Fintype.card_subtype, Fintype.card_congr e, G.dart_card_eq_twice_card_edges,
      card_univ, Fintype.card_prod, ← sq] at total
    rw [hcard, h]
    nlinarith only [total, congrArg (fun a : ℕ => r * a) total, est]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3.H2 := by
  classical
  intro p hp k hk A
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  let P := univ.filter fun u : ZMod p × ZMod p => ∀ i : Fin k, u.1 + (i.val : ZMod p)*u.2 ∈ A
  let m := min k p - 1
  let c : ZMod p := m
  have hm : m < min k p ∧ 0 < m := by have := hp.two_le; dsimp [m]; omega
  have hc : c ≠ 0 := by
    intro hz
    have := Nat.le_of_dvd hm.2 ((ZMod.natCast_eq_zero_iff m p).mp hz)
    omega
  let E := P.image (fun u => (u.1, u.1 + c*u.2))
  have extend (a d : ZMod p) (H : ∀ i : Fin (min k p), a + (i.val : ZMod p)*d ∈ A) :
      (a,d) ∈ P := by
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i
    have hi := lt_min ((Nat.mod_le i.val p).trans_lt i.isLt) (Nat.mod_lt i.val hp.pos)
    simpa only [ZMod.natCast_mod] using H ⟨_, hi⟩
  have rev (u) (hu : u ∈ E) : u.swap ∈ E := by
    obtain ⟨⟨a,d⟩, hP, rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨(a+c*d,-d), extend _ _ ?_, Prod.ext ?_ ?_⟩
    · intro i
      have hi := i.isLt
      have hv := (mem_filter.mp hP).2 ⟨m-i.val, by omega⟩
      have hcast : ((m-i.val : ℕ) : ZMod p) = c-i.val :=
        Nat.cast_sub (by dsimp [m]; omega)
      rw [show a+c*d+(i.val : ZMod p)*(-d) = a+(c-i.val)*d by ring, ← hcast]
      exact hv
    · rfl
    · change a+c*d+c*(-d) = a
      ring
  let G : SimpleGraph A := {
    Adj := fun x y => (x.val,y.val) ∉ E
    symm := ⟨fun _ _ hx hy => hx (rev _ hy)⟩
    loopless := ⟨fun x hx => hx <| mem_image.mpr
      ⟨(x.val,0), extend _ _ (fun _ => by simpa using x.property), by simp⟩⟩ }
  obtain ⟨C,hC,hsize⟩ := clique_bound G
  refine ⟨C.image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact u.property
  · intro a d hap
    by_contra hd
    obtain ⟨x,hx,hxv⟩ := mem_image.mp (by simpa using hap ⟨0, by omega⟩ :
      a ∈ C.image Subtype.val)
    obtain ⟨y,hy,hyv⟩ := mem_image.mp (hap ⟨m, by omega⟩)
    change y.val = a+c*d at hyv
    have hne : x ≠ y := by
      rintro rfl
      apply mul_ne_zero hc hd
      linear_combination hxv - hyv
    apply hC hx hy hne
    change (x.val,y.val) ∈ E
    rw [hxv, hyv]
    refine mem_image.mpr ⟨(a,d), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    intro i
    obtain ⟨u,_,hu⟩ := mem_image.mp (hap i)
    exact hu ▸ u.property
  · have hb : (univ.filter fun u : A × A => ¬G.Adj u.1 u.2).card ≤ E.card := by
      apply card_le_card_of_injOn (fun u : A × A => (u.1.val,u.2.val))
      · intro u hu
        simpa [G] using (mem_filter.mp hu).2
      · intro x _ y _ he
        exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    rw [card_image_of_injective _ Subtype.val_injective]
    exact (by simpa using hsize : A.card ^ 2 ≤ _).trans
      (Nat.mul_le_mul_left _ (hb.trans card_image_le))
