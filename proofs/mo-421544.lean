import OMAStatements.S_mo_421544
import Mathlib.Tactic.Ring

open OMA.S_mo_421544

namespace OMA.P_mo_421544

theorem pair_step (m n : Nat) : cantorPair m (n + 1) = cantorPair (m + 1) n + 1 := by
  unfold cantorPair
  rw [show m + (n + 1) = m + 1 + n by omega]
  omega

theorem pair_turn (n : Nat) : cantorPair (n + 1) 0 = cantorPair 0 n + 1 := by
  unfold cantorPair
  simp only [Nat.add_zero, Nat.zero_add]
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

theorem unpair_pair_aux (z : Nat) :
    ∀ m n, cantorPair m n = z → cantorUnpair z = (m, n) := by
  induction z with
  | zero =>
    intro m n h
    cases n with
    | zero =>
      cases m with
      | zero => rfl
      | succ m => rw [pair_turn] at h; omega
    | succ n => rw [pair_step] at h; omega
  | succ z ih =>
    intro m n h
    cases n with
    | zero =>
      cases m with
      | zero => change 0 = z + 1 at h; omega
      | succ m =>
        rw [pair_turn] at h
        rw [cantorUnpair, ih 0 m (by omega)]
    | succ n =>
      rw [pair_step] at h
      rw [cantorUnpair, ih (m + 1) n (by omega)]

theorem pair_unpair (z : Nat) : cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [cantorUnpair]
    generalize h : cantorUnpair z = p at ih ⊢
    obtain ⟨m, n⟩ := p
    cases m with
    | zero => exact (pair_turn n).trans (congrArg (· + 1) ih)
    | succ m => exact (pair_step m n).trans (congrArg (· + 1) ih)

theorem sat_subst (M : Type) (E : M → M → Prop) (φ : SetFormula)
    (σ : Nat → Nat) (ρ : Nat → M) :
    Sat M E (substVar φ σ) ρ ↔ Sat M E φ (fun i => ρ (σ i)) := by
  induction φ generalizing σ ρ with
  | mem => rfl
  | eq => rfl
  | neg φ ih => simp only [substVar, Sat, ih]
  | imp φ ψ ihφ ihψ => simp only [substVar, Sat, ihφ, ihψ]
  | ex φ ih =>
    simp only [substVar, Sat, ih]
    apply exists_congr
    intro a
    have h : (fun i => envCons a ρ (liftRenaming σ i)) = envCons a (fun i => ρ (σ i)) := by
      funext i
      cases i <;> rfl
    rw [h]

theorem diagonal {M : Type} {E : M → M → Prop} {b : Nat → M}
    (φ : SetFormula) (p : Nat → M)
    (h : ∀ a : M, ∃ n : Nat, ∀ m : Nat,
      realOfElem E b a m ↔ Sat M E φ (envCons (b n) (envCons (b m) p))) :
    IsDefinableReal M E b (fun n => Sat M E (diagFormula φ) (envCons (b n) p)) ∧
    (∀ a : M, ¬ ∀ n : Nat,
      Sat M E (diagFormula φ) (envCons (b n) p) ↔ realOfElem E b a n) ∧
    ¬ IsGapOrdinal M E b := by
  have hd : IsDefinableReal M E b (fun n => Sat M E (diagFormula φ) (envCons (b n) p)) :=
    ⟨diagFormula φ, p, fun _ => Iff.rfl⟩
  have hn (a : M) (ha : ∀ n, Sat M E (diagFormula φ) (envCons (b n) p) ↔ realOfElem E b a n) :
      False := by
    obtain ⟨n, hn⟩ := h a
    have hh := (ha n).trans (hn n)
    simp only [diagFormula, Sat, sat_subst] at hh
    have he : (fun i => envCons (b n) p (match i with
        | 0 => 0 | 1 => 0 | k + 2 => k + 1)) = envCons (b n) (envCons (b n) p) := by
      funext i
      rcases i with _ | _ | i <;> rfl
    have hf := (not_congr (Iff.of_eq (congrArg (Sat M E φ) he.symm))).trans hh
    exact (fun hp => (hf.mpr hp) hp) (hf.mp (fun hp => (hf.mpr hp) hp))
  exact ⟨hd, hn, fun hg => let ⟨a, ha⟩ := hg _ hd; hn a ha⟩

def conj (φ ψ : SetFormula) : SetFormula := .neg (.imp φ (.neg ψ))

theorem sat_conj (M : Type) (E : M → M → Prop) (φ ψ : SetFormula) (ρ : Nat → M) :
    Sat M E (conj φ ψ) ρ ↔ Sat M E φ ρ ∧ Sat M E ψ ρ := by
  classical
  simp [conj, Sat]

def enumTree (L : ConstructibleLevel) (tree : SetFormula) : SetFormula :=
  .ex (.ex (conj
    (substVar L.natPred (fun i => if i = 0 then 0 else i + 3))
    (conj
      (substVar L.natPred (fun i => if i = 0 then 1 else i + 3))
      (conj
        (substVar L.pairForm (fun i => if i < 3 then i else i + 1))
        (substVar tree (fun i => if i < 2 then i else i + 1))))))

theorem enumTree_spec (L : ConstructibleLevel) (tree : SetFormula) (n m : L.M) :
    Sat L.M L.E (enumTree L tree) (envCons n (envCons m L.baseParams)) ↔
      ∃ j l : L.M,
        (∃ a : Nat, l = L.natEmb a) ∧ (∃ b : Nat, j = L.natEmb b) ∧
        Sat L.M L.E L.pairForm (envCons l (envCons j (envCons n L.baseParams))) ∧
        Sat L.M L.E tree (envCons l (envCons j (envCons m L.baseParams))) := by
  simp only [enumTree, Sat, sat_conj, sat_subst]
  apply exists_congr
  intro j
  apply exists_congr
  intro l
  have h0 : (fun i => envCons l (envCons j (envCons n (envCons m L.baseParams)))
      (if i = 0 then 0 else i + 3)) = envCons l L.baseParams := by
    funext i
    rcases i with _ | i <;> rfl
  have h1 : (fun i => envCons l (envCons j (envCons n (envCons m L.baseParams)))
      (if i = 0 then 1 else i + 3)) = envCons j L.baseParams := by
    funext i
    rcases i with _ | i <;> rfl
  have hp : (fun i => envCons l (envCons j (envCons n (envCons m L.baseParams)))
      (if i < 3 then i else i + 1)) = envCons l (envCons j (envCons n L.baseParams)) := by
    funext i
    rcases i with _ | _ | _ | i <;> rfl
  have ht : (fun i => envCons l (envCons j (envCons n (envCons m L.baseParams)))
      (if i < 2 then i else i + 1)) = envCons l (envCons j (envCons m L.baseParams)) := by
    funext i
    rcases i with _ | _ | i <;> rfl
  rw [h0, h1, hp, ht, L.natPred_spec, L.natPred_spec]

theorem gap_excludes (L : ConstructibleLevel) (hg : IsGapOrdinal L.M L.E L.natEmb)
    (x : L.M) (hx : IsRealWellOrder (realOfElem L.E L.natEmb x))
    (emb : StageOrderEmbedding L.Stage L.stageLt (realOfElem L.E L.natEmb x)) :
    False := by
  obtain ⟨tree, htree⟩ := L.treeCoding x hx emb
  apply (diagonal (enumTree L tree) L.baseParams ?_).2.2 hg
  intro a
  obtain ⟨e, he⟩ := htree a
  let k := emb.toFun (L.stageOf a)
  refine ⟨cantorPair k e, fun m => ?_⟩
  rw [enumTree_spec]
  constructor
  · intro hm
    exact ⟨L.natEmb e, L.natEmb k, ⟨k, rfl⟩, ⟨e, rfl⟩,
      (L.pairForm_spec k e _).mpr rfl, (he m).mp hm⟩
  · rintro ⟨_, _, ⟨l, rfl⟩, ⟨j, rfl⟩, hp, ht⟩
    have hpair := (L.pairForm_spec l j _).mp hp
    have heq := (unpair_pair_aux _ l j hpair).symm.trans (unpair_pair_aux _ k e rfl)
    cases heq
    exact (he m).mpr ht

def omegaRel (m _ : Nat) : Prop := (cantorUnpair m).1 < (cantorUnpair m).2

theorem omega_rel (x m n : Nat) :
    relOfReal (realOfElem omegaRel id x) m n ↔ m < n := by
  change (cantorUnpair (cantorPair m n)).1 < (cantorUnpair (cantorPair m n)).2 ↔ m < n
  rw [unpair_pair_aux _ m n rfl]

end OMA.P_mo_421544

open OMA.P_mo_421544

theorem OMA.solution : type_of% @OMA.S_mo_421544.main := by
  refine ⟨⟨fun m n => unpair_pair_aux _ m n rfl, pair_unpair⟩, sat_subst,
    fun _ _ _ => diagonal, gap_excludes, ?_⟩
  refine ⟨Nat, omegaRel, id, 0, ?_, ?_, ?_⟩
  · constructor
    · intro m h
      exact (Nat.lt_irrefl m) ((omega_rel 0 m m).mp h)
    · intro a b c hab hbc
      exact (omega_rel 0 a c).mpr (Nat.lt_trans ((omega_rel 0 a b).mp hab) ((omega_rel 0 b c).mp hbc))
    · intro a b _ _
      simpa only [omega_rel] using Nat.lt_trichotomy a b
    · exact Subrelation.wf (fun h => (omega_rel 0 _ _).mp h) Nat.lt_wfRel.wf
  · exact ⟨⟨id, fun s => ⟨s + 1, Or.inl ((omega_rel 0 s (s + 1)).mpr (Nat.lt_succ_self s))⟩,
      fun a b h => (omega_rel 0 a b).mpr h⟩⟩
  · exact (diagonal (.mem 1 0) id (fun a => ⟨a, fun _ => Iff.rfl⟩)).2.2
