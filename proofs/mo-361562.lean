import OMAStatements.S_mo_361562

open OMA.S_mo_361562

namespace OMA

lemma mo361562_subst {X : Type} {V : Set (X → ℕ)} {f : U} {g : X → ℕ}
    (hf : KalmarElementary f) (hg : E V g) : E V (f ∘ g) := by
  refine E.subst g hf ?_
  intro v hv
  have h : v = id := by simpa using hv
  subst v
  exact hg

lemma mo361562_closure : KalmarClosure {f : U | KalmarElementary f} := by
  have hid : KalmarElementary id := E.var (by simp)
  have hfst : KalmarElementary (fun x => x.unpair.1) := E.fst hid
  have hsnd : KalmarElementary (fun x => x.unpair.2) := E.snd hid
  have houter : E (ext ({id} : Set U)) (fun p => p.1) := by
    apply E.var
    apply Set.mem_insert_of_mem
    exact ⟨id, by simp, rfl⟩
  have hindex : E (ext ({id} : Set U)) (fun p => p.2) := by
    apply E.var
    exact Set.mem_insert _ _
  refine ⟨E.zero, hid, E.succ hid, hfst, hsnd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf g hg
    exact mo361562_subst hf hg
  · intro f hf g hg
    exact E.add hf hg
  · intro f hf g hg
    exact E.sub hf hg
  · intro f hf g hg
    exact E.pair hf hg
  · intro f hf
    exact E.sum hsnd (mo361562_subst hf (E.pair (E.fst houter) hindex))
  · intro f hf
    exact E.prod hsnd (mo361562_subst hf (E.pair (E.fst houter) hindex))

lemma mo361562_interp {C : Set U} (hC : KalmarClosure C) {X : Type}
    {V : Set (X → ℕ)} {f : X → ℕ} (hf : E V f) :
    ∀ k : ℕ → X, (∀ v ∈ V, v ∘ k ∈ C) → f ∘ k ∈ C := by
  rcases hC with ⟨hz, hid, hsucc, hfst, hsnd, hcomp, hadd, hsub, hpair, hsum, hprod⟩
  induction hf with
  | @var X V f hv =>
    intro k hk
    exact hk f hv
  | zero =>
    intro k hk
    exact hz
  | succ hf ih =>
    intro k hk
    exact hcomp _ hsucc _ (ih k hk)
  | add hf hg ihf ihg =>
    intro k hk
    exact hadd _ (ihf k hk) _ (ihg k hk)
  | sub hf hg ihf ihg =>
    intro k hk
    exact hsub _ (ihf k hk) _ (ihg k hk)
  | pair hf hg ihf ihg =>
    intro k hk
    exact hpair _ (ihf k hk) _ (ihg k hk)
  | fst hf ih =>
    intro k hk
    exact hcomp _ hfst _ (ih k hk)
  | snd hf ih =>
    intro k hk
    exact hcomp _ hsnd _ (ih k hk)
  | @subst X Y V W f j hf hvars ihf ihvars =>
    intro k hk
    exact ihf (j ∘ k) (fun v hv => ihvars v hv k hk)
  | @sum X V b f hb hf ihb ihf =>
    intro k hk
    let j : ℕ → X × ℕ := fun t => (k t.unpair.1, t.unpair.2)
    have hu : f ∘ j ∈ C := ihf j (by
      intro v hv
      rcases Set.mem_insert_iff.mp hv with h | h
      · subst v
        exact hsnd
      · rcases h with ⟨w, hw, rfl⟩
        exact hcomp _ (hk w hw) _ hfst)
    have hp := hpair id hid (b ∘ k) (ihb k hk)
    simpa [Function.comp_def, j, Nat.unpair_pair] using hcomp _ (hsum _ hu) _ hp
  | @prod X V b f hb hf ihb ihf =>
    intro k hk
    let j : ℕ → X × ℕ := fun t => (k t.unpair.1, t.unpair.2)
    have hu : f ∘ j ∈ C := ihf j (by
      intro v hv
      rcases Set.mem_insert_iff.mp hv with h | h
      · subst v
        exact hsnd
      · rcases h with ⟨w, hw, rfl⟩
        exact hcomp _ (hk w hw) _ hfst)
    have hp := hpair id hid (b ∘ k) (ihb k hk)
    simpa [Function.comp_def, j, Nat.unpair_pair] using hcomp _ (hprod _ hu) _ hp

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_361562.main := by
  refine ⟨OMA.mo361562_closure, ?_⟩
  intro C hC f hf
  exact OMA.mo361562_interp hC hf id (by
    intro v hv
    have h : v = id := by simpa using hv
    subst v
    exact hC.2.1)
