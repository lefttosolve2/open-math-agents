import OMAStatements.S_mo_368240

namespace SwapClub
open OMA.S_mo_368240
open scoped Ordinal
open Ordinal

private theorem bound {ι : Type} [Countable ι] (f : ι → W) :
    ∃ b : W, ∀ i, f i < b := by
  let e := (ToType.mk (o := (ω₁ : Ordinal.{0}))).symm
  let g := fun i => (e (f i)).val
  have h : (⨆ i, g i) < ω₁ := iSup_lt_omega_one (fun i => (e (f i)).prop)
  refine ⟨e.symm ⟨Order.succ (⨆ i, g i), (Cardinal.isSuccLimit_omega 1).succ_lt h⟩, fun i => ?_⟩
  apply e.lt_iff_lt.mp
  rw [e.apply_symm_apply]
  exact Order.lt_succ_of_le (le_ciSup (bddAbove_of_small) i : g i ≤ ⨆ j, g j)

private theorem limitW (f : ℕ → W) (hf : StrictMono f) :
    ∃ d : W, (∀ n, f n < d) ∧ ∀ a < d, ∃ n, a < f n := by
  obtain ⟨b,hb⟩ := bound f
  let S := {x : W | ∀ n, f n < x}
  have hs : S.Nonempty := ⟨b,hb⟩
  refine ⟨wellFounded_lt.min S hs, wellFounded_lt.min_mem S hs, ?_⟩
  intro a ha
  by_contra! h
  exact wellFounded_lt.not_lt_min S (show a ∈ S from
    fun n => (hf (Nat.lt_succ_self n)).trans_le (h _)) ha

private theorem upper (f : ℕ → Cond) (h : Monotone fun n => (f n).val) :
    ∃ r : Cond, ∀ n, Extends r (f n) := by
  refine ⟨⟨⋃ n, (f n).val, Set.countable_iUnion (fun n => (f n).property.1), ?_⟩,
    fun n => Set.subset_iUnion (fun k => (f k).val) n⟩
  intro a i j hi hj
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hi
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hj
  exact (f (max n m)).property.2 a i j (h (le_max_left n m) hn) (h (le_max_right n m) hm)

private def Below (q : Cond) (d : W) := ∀ z ∈ q.val, z.1 < d

private theorem support (q : Cond) : ∃ d, Below q d := by
  let : Countable q.val := q.property.1.to_subtype
  obtain ⟨b,hb⟩ := bound (fun x : q.val => x.val.1)
  exact ⟨b, fun z hz => hb ⟨z,hz⟩⟩

-- Require witnesses below d densely, so that the resulting name is closed.
private def core (p : Cond) (C : SubsetName) : SubsetName := fun d =>
  {q | (∃ a, a < d) ∧ Below p d ∧ ∀ a < d, ∀ t, Extends t q →
    ∃ r, Extends r t ∧ ∃ b, a < b ∧ b < d ∧ ∃ s, Extends r s ∧ Below s d ∧ ForcesMem s b C}

private theorem coreClub {p : Cond} {C : SubsetName} (hc : ForcesClub p C) :
    ForcesClub p (core p C) := by
  constructor
  · intro a q hq
    let T := {s : Cond // Extends s p} × W
    have step : ∀ x : T, ∃ y : T, Extends y.1.val x.1.val ∧ x.2 < y.2 ∧
        Below x.1.val y.2 ∧ ForcesMem y.1.val y.2 C := by
      intro x
      obtain ⟨d,hd⟩ := support x.1.val
      obtain ⟨r,hr,b,hb,hc'⟩ := hc.1 (max d x.2) x.1.val x.1.property
      exact ⟨(⟨r, Set.Subset.trans x.1.property hr⟩, b), hr,
        (le_max_right _ _).trans_lt hb,
        fun z hz => (hd z hz).trans ((le_max_left _ _).trans_lt hb), hc'⟩
    choose g hg using step
    let f : ℕ → T := Nat.rec (motive := fun _ => T) (⟨q,hq⟩, a) (fun _ x => g x)
    have hm : Monotone (fun n => (f n).1.val.val) :=
      monotone_nat_of_le_succ (fun n => (hg (f n)).1)
    have hs : StrictMono (fun n => (f n).2) :=
      strictMono_nat_of_lt_succ (fun n => (hg (f n)).2.1)
    obtain ⟨d,hd,hl⟩ := limitW _ hs
    obtain ⟨r,hr⟩ := upper (fun n => (f n).1.val) hm
    have hb : ∀ n, Below (f n).1.val d :=
      fun n z hz => ((hg (f n)).2.2.1 z hz).trans (hd (n+1))
    refine ⟨r, hr 0, d, hd 0, ?_⟩
    intro t ht
    refine ⟨t, Set.Subset.rfl, r, ?_, ht⟩
    refine ⟨⟨a, hd 0⟩, fun z hz => hb 0 z (hq hz), ?_⟩
    intro u hu v hv
    obtain ⟨n,hn⟩ := hl u hu
    exact ⟨v, Set.Subset.rfl, (f (n+1)).2, hn.trans (hs (Nat.lt_succ_self n)),
      hd (n+1), (f (n+1)).1.val, Set.Subset.trans (hr (n+1)) hv, hb (n+1), (hg (f n)).2.2.2⟩
  · intro q _ d hpos hco t ht
    obtain ⟨a,ha⟩ := hpos
    obtain ⟨r,_,b,_,hbd,hm⟩ := hco a ha t ht
    obtain ⟨_,_,s,hs,_⟩ := hm r Set.Subset.rfl
    refine ⟨t, Set.Subset.rfl, t, ?_, Set.Subset.rfl⟩
    refine ⟨⟨a,ha⟩, fun z hz => (hs.2.1 z hz).trans hbd, ?_⟩
    intro u hu v hv
    obtain ⟨w,hw,c,huc,hcd,hmc⟩ := hco u hu v (Set.Subset.trans ht hv)
    obtain ⟨x,hx,y,hy,hxy⟩ := hmc w Set.Subset.rfl
    obtain ⟨l,hl,e,hue,hec,k,hk,hkc,hke⟩ := hy.2.2 u huc x hxy
    exact ⟨l, Set.Subset.trans hw (Set.Subset.trans hx hl), e,hue,hec.trans hcd,
      k,hk,fun z hz => (hkc z hz).trans hcd,hke⟩

private noncomputable def bit (d a : W) (i : Bool) := if a = d then !i else i

@[simp] private theorem twice (d a : W) (i : Bool) : bit d a (bit d a i) = i := by
  by_cases h : a = d <;> simp [bit,h]

private noncomputable def flipAt (d : W) (q : Cond) : Cond := by
  refine ⟨{z | (z.1, bit d z.1 z.2) ∈ q.val}, ?_, ?_⟩
  · apply (q.property.1.image (fun z => (z.1, bit d z.1 z.2))).mono
    rintro ⟨a,i⟩ hi
    exact ⟨(a,bit d a i), hi, by simp⟩
  · intro a i j hi hj
    simpa using congrArg (bit d a) (q.property.2 a (bit d a i) (bit d a j) hi hj)

@[simp] private theorem flipFlip (d : W) (q : Cond) : flipAt d (flipAt d q) = q := by
  apply Subtype.ext
  ext ⟨a,i⟩
  change (a, bit d a (bit d a i)) ∈ q.val ↔ _
  rw [twice]

private theorem flipExt (d : W) {q p : Cond} (h : Extends q p) :
    Extends (flipAt d q) (flipAt d p) := fun _ hz => h hz

private theorem fixed {d : W} {q : Cond} (h : Below q d) : flipAt d q = q := by
  apply Subtype.ext
  ext ⟨a,i⟩
  change (a, bit d a i) ∈ q.val ↔ (a,i) ∈ q.val
  by_cases ha : a = d
  · have hn : ∀ j, (a,j) ∉ q.val :=
      fun j hz => (ne_of_lt (show a < d from h (a,j) hz)) ha
    exact iff_of_false (hn _) (hn _)
  · simp [bit,ha]

private def swapName (A : SubsetName) : SubsetName := fun d => {q | flipAt d q ∈ A d}

private theorem swapTwice (A : SubsetName) : swapName (swapName A) = A := by
  funext d
  ext q
  change flipAt d (flipAt d q) ∈ A d ↔ _
  rw [flipFlip]

private theorem swapMem (q : Cond) (d : W) (A : SubsetName) :
    ForcesMem q d (swapName A) → ForcesMem (flipAt d q) d A := by
  intro h t ht
  have he := flipExt d ht
  rw [flipFlip] at he
  obtain ⟨r,hr,s,hs,hrs⟩ := h _ he
  exact ⟨flipAt d r, by simpa using flipExt d hr, flipAt d s, hs, flipExt d hrs⟩

private theorem transfer {p : Cond} {i : Bool} {A B : SubsetName}
    (h : ForcesLE p i A B) : ForcesLE p (!i) (swapName A) (swapName B) := by
  obtain ⟨C,hc,hinc⟩ := h
  refine ⟨core p C, coreClub hc, ?_⟩
  intro q hq d hi hm ha
  obtain ⟨_,_,s,hs,_⟩ := hm q Set.Subset.rfl
  have he := flipExt d hq
  rw [fixed hs.2.1] at he
  -- Flipping d fixes every bounded witness supplied by the core.
  have hco : ForcesCofinalBelow (flipAt d q) C d := by
    intro a had t ht
    have hu := flipExt d ht
    rw [flipFlip] at hu
    obtain ⟨u,hu',v,hv,huv⟩ := hm _ hu
    obtain ⟨r,hr,b,hab,hbd,k,hk,hkd,hkb⟩ := hv.2.2 a had u huv
    have hrt := flipExt d (Set.Subset.trans hu' hr)
    rw [flipFlip] at hrt
    have hrk := flipExt d hk
    rw [fixed hkd] at hrk
    exact ⟨flipAt d r, hrt, b, hab, hbd, fun w hw => hkb w (Set.Subset.trans hrk hw)⟩
  have hbit : (d,i) ∈ (flipAt d q).val := by
    change (d,bit d d i) ∈ q.val
    simpa [bit] using hi
  have hb := hinc _ he d hbit (hc.2 _ he d hs.1 hco) (swapMem q d A ha)
  have h' := swapMem (flipAt d q) d (swapName B)
  rw [flipFlip, swapTwice] at h'
  exact h' hb

end SwapClub
open SwapClub OMA.S_mo_368240

theorem OMA.solution : type_of% @OMA.S_mo_368240.main := by
  refine ⟨swapName, ?_, ?_⟩
  · intro p A B
    refine ⟨fun h => transfer h, fun h => ?_⟩
    simpa only [swapTwice, Bool.not_true] using transfer h
  · intro B
    refine ⟨swapName B, fun p => ?_⟩
    rw [swapTwice]
    suffices h : ForcesLE p true B B from ⟨h,h⟩
    refine ⟨fun _ => Set.univ, ?_, fun _ _ _ _ _ h => h⟩
    have hm : ∀ q d, ForcesMem q d (fun _ => Set.univ) :=
      fun _ _ t _ => ⟨t, Set.Subset.rfl, t, Set.mem_univ _, Set.Subset.rfl⟩
    refine ⟨?_, fun q _ d _ _ => hm q d⟩
    intro a q _
    obtain ⟨b,hb⟩ := bound (fun _ : Unit => a)
    exact ⟨q, Set.Subset.rfl, b, hb (), hm q b⟩
