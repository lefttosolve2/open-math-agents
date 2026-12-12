import OMAStatements.S_mo_227370
import Mathlib.Data.Finset.SDiff
open OMA.S_mo_227370 Finset
namespace Priority
variable {V : Type} {G : SimpleGraph V}
variable {S T : Finset V} {r : V → ℕ} {lo k : ℕ}

lemma restrict (h : Proper G S r lo k) (s : T ⊆ S) : Proper G T r lo k :=
  ⟨fun x hx => h.1 x (s hx), fun x hx y hy => h.2 x (s hx) y (s hy)⟩

lemma shift (h : Proper G S r lo k) : Paint G S k := by
  refine ⟨fun x => r x - lo, fun x hx => ?_, fun x hx y hy a => ?_⟩
  · have := h.1 x hx
    dsimp
    omega
  · have := h.1 x hx
    have := h.1 y hy
    have := h.2 x hx y hy a
    dsimp
    omega

lemma mono (h : Paint G S k) {j : ℕ} (le : k ≤ j) : Paint G S j := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c, fun x hx => by have := hc.1 x hx; omega, hc.2⟩

variable [DecidableEq V]

lemma existsPeel (G : SimpleGraph V) (r : V → ℕ) (S : Finset V) :
    ∃ T, Peel G r S T := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Paint G S 2
    · exact ⟨S,.stop h⟩
    let L := S.powerset.filter (fun B => ¬ Paint G B 2)
    obtain ⟨B,hb,minB⟩ := exists_min_image L Finset.card ⟨S, by simp [L,h]⟩
    obtain ⟨sub,bad⟩ := mem_filter.mp hb
    have bs := mem_powerset.mp sub
    have odd : Blossom G B := by
      refine ⟨bad,fun A ha => ?_⟩
      by_contra hn
      exact (card_lt_card ha).not_ge (minB A (mem_filter.mpr ⟨mem_powerset.mpr
        (Subset.trans ha.1 bs),hn⟩))
    have ne : B.Nonempty := by
      by_contra! b
      exact bad ⟨fun _ => 0, by simp [Proper,b]⟩
    obtain ⟨x,hx,top⟩ := exists_max_image B r ne
    obtain ⟨T,ht⟩ := ih _ (erase_ssubset (bs hx))
    exact ⟨T, .root bs odd hx top ht⟩

lemma endpoint (h : Peel G r S T) :
    T ⊆ S ∧ Paint G T 2 ∧ (S.Nonempty → T.Nonempty) := by
  induction h with
  | stop ok => exact ⟨Subset.rfl,ok,id⟩
  | @root S T B x sub odd mem best rest ih =>
    refine ⟨Subset.trans ih.1 (erase_subset _ _), ih.2.1, fun _ => ih.2.2 ?_⟩
    by_contra! e
    have eq (y : V) (hy : y ∈ B) : y = x := by
      by_contra yn
      have : y ∈ S.erase x := mem_erase.mpr ⟨yn, sub hy⟩
      simp [e] at this
    refine odd.1 ⟨fun _ => 0, fun _ _ => by simp, fun i hi j hj adj => ?_⟩
    exact (adj.ne ((eq i hi).trans (eq j hj).symm)).elim

lemma existsRun (G : SimpleGraph V) (r : V → ℕ) (S : Finset V) :
    ∃ j, Run G r S j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Paint G S 2
    · have e : ∃ k, Paint G S k := ⟨2,h⟩
      exact ⟨Nat.find e, .last (Nat.find_spec e) (Nat.find_min' e h)
        (fun _ => Nat.find_min' e)⟩
    obtain ⟨T,ht⟩ := existsPeel G r S
    have ne : S.Nonempty := by
      by_contra! b
      exact h ⟨fun _ => 0, by simp [Proper,b]⟩
    obtain ⟨a,b,n⟩ := endpoint ht
    obtain ⟨j,hj⟩ := ih _ (sdiff_ssubset a (n ne))
    exact ⟨2+j,.layer h ht hj⟩

lemma sound (h : Run G r S k) : Paint G S k := by
  induction h with
  | last ok _ _ => exact ok
  | @layer S T j bad stage next ih =>
    obtain ⟨a,ha⟩ := (endpoint stage).2.1
    obtain ⟨b,hb⟩ := ih
    refine ⟨fun x => if x ∈ T then a x else 2 + b x, ?_, ?_⟩
    · intro x hx
      by_cases ht : x ∈ T
      · have := ha.1 x ht
        simp only [if_pos ht]
        omega
      · have := hb.1 x (mem_sdiff.mpr ⟨hx,ht⟩)
        simp only [if_neg ht]
        omega
    · intro x hx y hy hxy
      dsimp only
      split_ifs with tx ty ty
      · exact ha.2 x tx y ty hxy
      · have := ha.1 x tx
        omega
      · have := ha.1 y ty
        omega
      · exact fun e => hb.2 x (mem_sdiff.mpr ⟨hx,tx⟩) y (mem_sdiff.mpr ⟨hy,ty⟩)
          hxy (Nat.add_left_cancel e)

-- A root always lies above the first two available colors.
lemma remaining (h : Peel G r S T) (c : Proper G S r lo k) :
    Proper G (S \ T) r (lo+2) (k-2) := by
  refine ⟨?_, (restrict c sdiff_subset).2⟩
  induction h with
  | stop ok => simp
  | @root S T B x sub odd mem best rest ih =>
    have high : lo+2 ≤ r x := by
      by_contra! low
      apply odd.1
      apply shift (lo := lo) (r := r)
      exact ⟨fun y hy => ⟨(c.1 y (sub hy)).1, (best y hy).trans_lt low⟩, (restrict c sub).2⟩
    intro y hy
    by_cases e : y = x
    · have := c.1 x (sub mem)
      subst y
      omega
    obtain ⟨ys,nt⟩ := mem_sdiff.mp hy
    exact ih (restrict c (erase_subset _ _)) y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,ys⟩,nt⟩)

lemma optimal {j : ℕ} (h : Run G r S j) (c : Proper G S r lo k) : j ≤ k := by
  induction h generalizing lo k with
  | last ok small least => exact least k (shift c)
  | layer bad stage next ih =>
    have := ih (remaining stage c)
    have : ¬ k ≤ 2 := fun le => bad (mono (shift c) le)
    omega

end Priority
open Priority

theorem OMA.solution : type_of% @OMA.S_mo_227370.main := by
  intro V inst G S
  refine ⟨fun r => existsRun G r S, fun _ _ h => sound h,
    fun _ _ c _ sub _ h => optimal h (restrict c sub), ?_⟩
  intro k
  constructor
  · rintro ⟨r,c⟩
    exact ⟨r,fun _ h => optimal h c⟩
  · rintro ⟨r,le⟩
    obtain ⟨j,h⟩ := existsRun G r S
    exact Priority.mono (sound h) (le j h)
