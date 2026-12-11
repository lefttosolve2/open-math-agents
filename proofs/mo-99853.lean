-- Upstream: statements/mo-99853.lean (declaration OMA.S_mo_99853.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_99853
import Mathlib

namespace OMA.S_mo_99853

theorem mem_fm {V X : Type} (l : List (V × Nat)) (B : Nat) (g : V → Nat → X) (x : X) :
    x ∈ l.filterMap (fun p => if p.2 ≤ B then some (g p.1 p.2) else none) ↔
      ∃ v c, (v, c) ∈ l ∧ c ≤ B ∧ x = g v c := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, c⟩, hm, hf⟩
    dsimp only at hf
    by_cases h : c ≤ B
    · rw [if_pos h] at hf
      exact ⟨v, c, hm, h, (Option.some.inj hf).symm⟩
    · rw [if_neg h] at hf
      exact absurd hf (by simp)
  · rintro ⟨v, c, hm, h, rfl⟩
    refine ⟨(v, c), hm, ?_⟩
    show (if c ≤ B then some (g v c) else none) = some (g v c)
    rw [if_pos h]

section
variable {V : Type} (G : ResourceGame V)

theorem mem_lLB (u : V) (a b : Nat) (x : V × Nat × Nat) :
    x ∈ legalLeftBurned G u a b ↔ ∃ v c, (v, c) ∈ G.leftMoves u ∧ c ≤ a ∧ x = (v, a - c, b) :=
  mem_fm _ _ (fun v c => (v, a - c, b)) x

theorem mem_lRB (u : V) (a b : Nat) (x : V × Nat × Nat) :
    x ∈ legalRightBurned G u a b ↔ ∃ v c, (v, c) ∈ G.rightMoves u ∧ c ≤ b ∧ x = (v, a, b - c) :=
  mem_fm _ _ (fun v c => (v, a, b - c)) x

theorem mem_lLT (u : V) (a b : Nat) (x : V × Nat × Nat) :
    x ∈ legalLeftTransfer G u a b ↔
      ∃ v c, (v, c) ∈ G.leftMoves u ∧ c ≤ a ∧ x = (v, a - c, b + c) :=
  mem_fm _ _ (fun v c => (v, a - c, b + c)) x

theorem mem_lRT (u : V) (a b : Nat) (x : V × Nat × Nat) :
    x ∈ legalRightTransfer G u a b ↔
      ∃ v c, (v, c) ∈ G.rightMoves u ∧ c ≤ b ∧ x = (v, a + c, b - c) :=
  mem_fm _ _ (fun v c => (v, a + c, b - c)) x

end

theorem leftWins_mk_iff (L R : List Game) :
    LeftWinsGame (Game.mk L R) ↔ ∃ gl gr, Game.mk gl gr ∈ L ∧ ∀ g' ∈ gr, LeftWinsGame g' := by
  constructor
  · intro h
    cases h with
    | intro hm hall => exact ⟨_, _, hm, hall⟩
  · rintro ⟨gl, gr, hm, hall⟩
    exact LeftWinsGame.intro hm hall

theorem rightWins_mk_iff (L R : List Game) :
    RightWinsGame (Game.mk L R) ↔ ∃ gl gr, Game.mk gl gr ∈ R ∧ ∀ g' ∈ gl, RightWinsGame g' := by
  constructor
  · intro h
    cases h with
    | intro hm hall => exact ⟨_, _, hm, hall⟩
  · rintro ⟨gl, gr, hm, hall⟩
    exact RightWinsGame.intro hm hall

section Generic
variable {S : Type} (lm rm : S → List S) (rk : S → Nat)
  (hL : ∀ s t, t ∈ lm s → rk t < rk s) (hR : ∀ s t, t ∈ rm s → rk t < rk s)
  (aux : Nat → S → Game) (h0 : ∀ s, aux 0 s = Game.mk [] [])
  (hs : ∀ k s, aux (k + 1) s = Game.mk ((lm s).map (aux k)) ((rm s).map (aux k)))

include hL hR h0 hs in
theorem gen_left (W : S → Prop) (hW : ∀ s, W s ↔ ∃ t ∈ lm s, ∀ t' ∈ rm t, W t') :
    ∀ k s, rk s ≤ k → (LeftWinsGame (aux k s) ↔ W s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hsk
    rw [hW s]
    cases k with
    | zero =>
      rw [h0]
      constructor
      · intro h
        cases h with
        | intro hm _ => simp at hm
      · rintro ⟨t, ht, _⟩
        have := hL s t ht
        omega
    | succ k =>
      rw [hs, leftWins_mk_iff]
      constructor
      · rintro ⟨gl, gr, hmem, hall⟩
        obtain ⟨t, ht, heq⟩ := List.mem_map.1 hmem
        refine ⟨t, ht, fun t' ht' => ?_⟩
        have h1 := hL s t ht
        have h2 := hR t t' ht'
        cases k with
        | zero => omega
        | succ k =>
          rw [hs] at heq
          injection heq with _ hgr
          have hmem' : aux k t' ∈ gr := by
            rw [← hgr]
            exact List.mem_map.2 ⟨t', ht', rfl⟩
          exact (ih k (by omega) t' (by omega)).1 (hall _ hmem')
      · rintro ⟨t, ht, hall⟩
        have h1 := hL s t ht
        cases k with
        | zero =>
          refine ⟨[], [], ?_, fun g' hg' => by simp at hg'⟩
          rw [← h0 t]
          exact List.mem_map.2 ⟨t, ht, rfl⟩
        | succ k =>
          refine ⟨(lm t).map (aux k), (rm t).map (aux k), ?_, fun g' hg' => ?_⟩
          · rw [← hs]
            exact List.mem_map.2 ⟨t, ht, rfl⟩
          · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hg'
            have h2 := hR t t' ht'
            exact (ih k (by omega) t' (by omega)).2 (hall t' ht')

include hL hR h0 hs in
theorem gen_right (W : S → Prop) (hW : ∀ s, W s ↔ ∃ t ∈ rm s, ∀ t' ∈ lm t, W t') :
    ∀ k s, rk s ≤ k → (RightWinsGame (aux k s) ↔ W s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hsk
    rw [hW s]
    cases k with
    | zero =>
      rw [h0]
      constructor
      · intro h
        cases h with
        | intro hm _ => simp at hm
      · rintro ⟨t, ht, _⟩
        have := hR s t ht
        omega
    | succ k =>
      rw [hs, rightWins_mk_iff]
      constructor
      · rintro ⟨gl, gr, hmem, hall⟩
        obtain ⟨t, ht, heq⟩ := List.mem_map.1 hmem
        refine ⟨t, ht, fun t' ht' => ?_⟩
        have h1 := hR s t ht
        have h2 := hL t t' ht'
        cases k with
        | zero => omega
        | succ k =>
          rw [hs] at heq
          injection heq with hgl _
          have hmem' : aux k t' ∈ gl := by
            rw [← hgl]
            exact List.mem_map.2 ⟨t', ht', rfl⟩
          exact (ih k (by omega) t' (by omega)).1 (hall _ hmem')
      · rintro ⟨t, ht, hall⟩
        have h1 := hR s t ht
        cases k with
        | zero =>
          refine ⟨[], [], ?_, fun g' hg' => by simp at hg'⟩
          rw [← h0 t]
          exact List.mem_map.2 ⟨t, ht, rfl⟩
        | succ k =>
          refine ⟨(lm t).map (aux k), (rm t).map (aux k), ?_, fun g' hg' => ?_⟩
          · rw [← hs]
            exact List.mem_map.2 ⟨t, ht, rfl⟩
          · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hg'
            have h2 := hL t t' ht'
            exact (ih k (by omega) t' (by omega)).2 (hall t' ht')

include hL hR h0 hs in
theorem gen_second (W : S → Prop) (hW : ∀ s, W s ↔ ∃ t ∈ lm s, ∀ t' ∈ rm t, W t') :
    ∀ k s, rk s ≤ k → (LeftSecondWinsGame (aux k s) ↔ ∀ t ∈ rm s, W t) := by
  intro k s hsk
  cases k with
  | zero =>
    rw [h0]
    constructor
    · intro _ t ht
      have := hR s t ht
      omega
    · intro _ g hg
      simp at hg
  | succ k =>
    rw [hs]
    show (∀ g ∈ (rm s).map (aux k), LeftWinsGame g) ↔ _
    constructor
    · intro h t ht
      have := hR s t ht
      exact (gen_left lm rm rk hL hR aux h0 hs W hW k t (by omega)).1
        (h _ (List.mem_map.2 ⟨t, ht, rfl⟩))
    · intro h g hg
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
      have := hR s t ht
      exact (gen_left lm rm rk hL hR aux h0 hs W hW k t (by omega)).2 (h t ht)

end Generic

theorem gen_det {S : Type} (lm rm : S → List S) (rk : S → Nat)
    (hL : ∀ s t, t ∈ lm s → rk t < rk s) (hR : ∀ s t, t ∈ rm s → rk t < rk s)
    (WL WR : S → Prop) (hWL : ∀ s, WL s ↔ ∃ t ∈ lm s, ∀ t' ∈ rm t, WL t')
    (hWR : ∀ s, WR s ↔ ∃ t ∈ rm s, ∀ t' ∈ lm t, WR t') :
    ∀ n s, rk s < n → ((∀ t ∈ rm s, WL t) ↔ ¬ WR s) := by
  intro n
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s hs
    rw [hWR s]
    constructor
    · rintro hall ⟨t, ht, hall'⟩
      obtain ⟨t', ht', h'⟩ := (hWL t).1 (hall t ht)
      have h1 := hR s t ht
      have h2 := hL t t' ht'
      exact ((ih t' (by omega)).1 h') (hall' t' ht')
    · intro hn t ht
      rw [hWL t]
      by_contra hc
      apply hn
      refine ⟨t, ht, fun t' ht' => ?_⟩
      by_contra hw
      have h1 := hR s t ht
      have h2 := hL t t' ht'
      exact hc ⟨t', ht', (ih t' (by omega)).2 hw⟩

section Inst
variable {V : Type} (G : ResourceGame V)

def lmB (s : V × Nat × Nat) : List (V × Nat × Nat) := legalLeftBurned G s.1 s.2.1 s.2.2
def rmB (s : V × Nat × Nat) : List (V × Nat × Nat) := legalRightBurned G s.1 s.2.1 s.2.2
def lmT (s : V × Nat × Nat) : List (V × Nat × Nat) := legalLeftTransfer G s.1 s.2.1 s.2.2
def rmT (s : V × Nat × Nat) : List (V × Nat × Nat) := legalRightTransfer G s.1 s.2.1 s.2.2
def rkS (s : V × Nat × Nat) : Nat := G.rank s.1
def auxB (k : Nat) (s : V × Nat × Nat) : Game := reduceBurnedAux G k s.1 s.2.1 s.2.2
def auxT (k : Nat) (s : V × Nat × Nat) : Game := reduceTransferAux G k s.1 s.2.1 s.2.2

theorem hLB : ∀ s t, t ∈ lmB G s → rkS G t < rkS G s := by
  rintro ⟨u, a, b⟩ t ht
  obtain ⟨v, c, hm, _, rfl⟩ := (mem_lLB G u a b t).1 ht
  exact G.left_rank u v c hm

theorem hRB : ∀ s t, t ∈ rmB G s → rkS G t < rkS G s := by
  rintro ⟨u, a, b⟩ t ht
  obtain ⟨v, c, hm, _, rfl⟩ := (mem_lRB G u a b t).1 ht
  exact G.right_rank u v c hm

theorem hLT : ∀ s t, t ∈ lmT G s → rkS G t < rkS G s := by
  rintro ⟨u, a, b⟩ t ht
  obtain ⟨v, c, hm, _, rfl⟩ := (mem_lLT G u a b t).1 ht
  exact G.left_rank u v c hm

theorem hRT : ∀ s t, t ∈ rmT G s → rkS G t < rkS G s := by
  rintro ⟨u, a, b⟩ t ht
  obtain ⟨v, c, hm, _, rfl⟩ := (mem_lRT G u a b t).1 ht
  exact G.right_rank u v c hm

theorem hsB : ∀ k s, auxB G (k + 1) s = Game.mk ((lmB G s).map (auxB G k)) ((rmB G s).map (auxB G k)) := by
  intro k s
  rfl

theorem hsT : ∀ k s, auxT G (k + 1) s = Game.mk ((lmT G s).map (auxT G k)) ((rmT G s).map (auxT G k)) := by
  intro k s
  rfl

theorem hWLB : ∀ s : V × Nat × Nat, LeftWinsBurned G s.1 s.2.1 s.2.2 ↔
    ∃ t ∈ lmB G s, ∀ t' ∈ rmB G t, LeftWinsBurned G t'.1 t'.2.1 t'.2.2 := by
  rintro ⟨u, a, b⟩
  rw [LeftWinsBurned]
  constructor
  · rintro ⟨v, c, hm, hc, hall⟩
    refine ⟨(v, a - c, b), (mem_lLB G u a b _).2 ⟨v, c, hm, hc, rfl⟩, fun t' ht' => ?_⟩
    obtain ⟨w, d, hm', hd, rfl⟩ := (mem_lRB G v (a - c) b t').1 ht'
    exact hall w d hm' hd
  · rintro ⟨t, ht, hall⟩
    obtain ⟨v, c, hm, hc, rfl⟩ := (mem_lLB G u a b t).1 ht
    exact ⟨v, c, hm, hc, fun w d hm' hd => hall (w, a - c, b - d) ((mem_lRB G v (a - c) b _).2 ⟨w, d, hm', hd, rfl⟩)⟩

theorem hWRB : ∀ s : V × Nat × Nat, RightWinsBurned G s.1 s.2.1 s.2.2 ↔
    ∃ t ∈ rmB G s, ∀ t' ∈ lmB G t, RightWinsBurned G t'.1 t'.2.1 t'.2.2 := by
  rintro ⟨u, a, b⟩
  rw [RightWinsBurned]
  constructor
  · rintro ⟨v, c, hm, hc, hall⟩
    refine ⟨(v, a, b - c), (mem_lRB G u a b _).2 ⟨v, c, hm, hc, rfl⟩, fun t' ht' => ?_⟩
    obtain ⟨w, d, hm', hd, rfl⟩ := (mem_lLB G v a (b - c) t').1 ht'
    exact hall w d hm' hd
  · rintro ⟨t, ht, hall⟩
    obtain ⟨v, c, hm, hc, rfl⟩ := (mem_lRB G u a b t).1 ht
    exact ⟨v, c, hm, hc, fun w d hm' hd => hall (w, a - d, b - c) ((mem_lLB G v a (b - c) _).2 ⟨w, d, hm', hd, rfl⟩)⟩

theorem hWLT : ∀ s : V × Nat × Nat, LeftWinsTransfer G s.1 s.2.1 s.2.2 ↔
    ∃ t ∈ lmT G s, ∀ t' ∈ rmT G t, LeftWinsTransfer G t'.1 t'.2.1 t'.2.2 := by
  rintro ⟨u, a, b⟩
  rw [LeftWinsTransfer]
  constructor
  · rintro ⟨v, c, hm, hc, hall⟩
    refine ⟨(v, a - c, b + c), (mem_lLT G u a b _).2 ⟨v, c, hm, hc, rfl⟩, fun t' ht' => ?_⟩
    obtain ⟨w, d, hm', hd, rfl⟩ := (mem_lRT G v (a - c) (b + c) t').1 ht'
    exact hall w d hm' hd
  · rintro ⟨t, ht, hall⟩
    obtain ⟨v, c, hm, hc, rfl⟩ := (mem_lLT G u a b t).1 ht
    exact ⟨v, c, hm, hc, fun w d hm' hd =>
      hall (w, a - c + d, b + c - d) ((mem_lRT G v (a - c) (b + c) _).2 ⟨w, d, hm', hd, rfl⟩)⟩

theorem hWRT : ∀ s : V × Nat × Nat, RightWinsTransfer G s.1 s.2.1 s.2.2 ↔
    ∃ t ∈ rmT G s, ∀ t' ∈ lmT G t, RightWinsTransfer G t'.1 t'.2.1 t'.2.2 := by
  rintro ⟨u, a, b⟩
  rw [RightWinsTransfer]
  constructor
  · rintro ⟨v, c, hm, hc, hall⟩
    refine ⟨(v, a + c, b - c), (mem_lRT G u a b _).2 ⟨v, c, hm, hc, rfl⟩, fun t' ht' => ?_⟩
    obtain ⟨w, d, hm', hd, rfl⟩ := (mem_lLT G v (a + c) (b - c) t').1 ht'
    exact hall w d hm' hd
  · rintro ⟨t, ht, hall⟩
    obtain ⟨v, c, hm, hc, rfl⟩ := (mem_lRT G u a b t).1 ht
    exact ⟨v, c, hm, hc, fun w d hm' hd =>
      hall (w, a + c - d, b - c + d) ((mem_lLT G v (a + c) (b - c) _).2 ⟨w, d, hm', hd, rfl⟩)⟩

theorem part1 (u : V) (bL bR : Nat) :
    (LeftWinsBurned G u bL bR ↔ LeftWinsGame (reduceBurned G u bL bR)) ∧
      (RightWinsBurned G u bL bR ↔ RightWinsGame (reduceBurned G u bL bR)) ∧
      (LeftWinsTransfer G u bL bR ↔ LeftWinsGame (reduceTransfer G u bL bR)) ∧
      (RightWinsTransfer G u bL bR ↔ RightWinsGame (reduceTransfer G u bL bR)) :=
  ⟨(gen_left (lmB G) (rmB G) (rkS G) (hLB G) (hRB G) (auxB G) (fun _ => rfl) (hsB G)
      (fun s => LeftWinsBurned G s.1 s.2.1 s.2.2) (hWLB G) (G.rank u) (u, bL, bR) le_rfl).symm,
    (gen_right (lmB G) (rmB G) (rkS G) (hLB G) (hRB G) (auxB G) (fun _ => rfl) (hsB G)
      (fun s => RightWinsBurned G s.1 s.2.1 s.2.2) (hWRB G) (G.rank u) (u, bL, bR) le_rfl).symm,
    (gen_left (lmT G) (rmT G) (rkS G) (hLT G) (hRT G) (auxT G) (fun _ => rfl) (hsT G)
      (fun s => LeftWinsTransfer G s.1 s.2.1 s.2.2) (hWLT G) (G.rank u) (u, bL, bR) le_rfl).symm,
    (gen_right (lmT G) (rmT G) (rkS G) (hLT G) (hRT G) (auxT G) (fun _ => rfl) (hsT G)
      (fun s => RightWinsTransfer G s.1 s.2.1 s.2.2) (hWRT G) (G.rank u) (u, bL, bR) le_rfl).symm⟩

theorem lsw_iff (u : V) (bL bR : Nat) :
    LeftSecondWinsBurned G u bL bR ↔ ∀ t ∈ rmB G (u, bL, bR), LeftWinsBurned G t.1 t.2.1 t.2.2 := by
  unfold LeftSecondWinsBurned
  constructor
  · intro h t ht
    obtain ⟨v, c, hm, hc, rfl⟩ := (mem_lRB G u bL bR t).1 ht
    exact h v c hm hc
  · intro h v c hm hc
    exact h (v, bL, bR - c) ((mem_lRB G u bL bR _).2 ⟨v, c, hm, hc, rfl⟩)

theorem part2 (u : V) (bL bR : Nat) :
    (LeftSecondWinsBurned G u bL bR ↔ LeftSecondWinsGame (reduceBurned G u bL bR)) ∧
      (LeftSecondWinsBurned G u bL bR ↔ ¬ RightWinsBurned G u bL bR) := by
  rw [lsw_iff]
  refine ⟨(gen_second (lmB G) (rmB G) (rkS G) (hLB G) (hRB G) (auxB G) (fun _ => rfl) (hsB G)
      (fun s => LeftWinsBurned G s.1 s.2.1 s.2.2) (hWLB G) (G.rank u) (u, bL, bR) le_rfl).symm, ?_⟩
  exact gen_det (lmB G) (rmB G) (rkS G) (hLB G) (hRB G) (fun s => LeftWinsBurned G s.1 s.2.1 s.2.2)
    (fun s => RightWinsBurned G s.1 s.2.1 s.2.2) (hWLB G) (hWRB G) (G.rank u + 1) (u, bL, bR)
    (Nat.lt_succ_self _)

theorem part3 : ∀ n (u : V), G.rank u < n → ∀ bL bL' bR bR' : Nat,
    bL ≤ bL' → bR' ≤ bR → LeftWinsBurned G u bL bR → LeftWinsBurned G u bL' bR' := by
  intro n
  induction n with
  | zero => intro u h; omega
  | succ n ih =>
    intro u hu bL bL' bR bR' h1 h2 h
    rw [LeftWinsBurned] at h ⊢
    obtain ⟨v, c, hm, hc, hall⟩ := h
    refine ⟨v, c, hm, by omega, fun w d hm' hd => ?_⟩
    have r1 := G.left_rank u v c hm
    have r2 := G.right_rank v w d hm'
    exact ih w (by omega) (bL - c) (bL' - c) (bR - d) (bR' - d) (by omega) (by omega)
      (hall w d hm' (by omega))

theorem part4 : ∀ s s' : V × Nat × Nat, ReachBurned G s s' → s'.2.1 ≤ s.2.1 ∧ s'.2.2 ≤ s.2.2 := by
  intro s s' h
  induction h with
  | refl s => exact ⟨le_rfl, le_rfl⟩
  | leftStep hm _ ih =>
    obtain ⟨v, c, _, _, he⟩ := (mem_lLB G _ _ _ _).1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨_, h1, h2⟩ := he
    simp only at ih ⊢
    omega
  | rightStep hm _ ih =>
    obtain ⟨v, c, _, _, he⟩ := (mem_lRB G _ _ _ _).1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨_, h1, h2⟩ := he
    simp only at ih ⊢
    omega

theorem part5 : ∀ s s' : V × Nat × Nat, ReachTransfer G s s' → s'.2.1 + s'.2.2 = s.2.1 + s.2.2 := by
  intro s s' h
  induction h with
  | refl s => rfl
  | leftStep hm _ ih =>
    obtain ⟨v, c, _, hc, he⟩ := (mem_lLT G _ _ _ _).1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨_, h1, h2⟩ := he
    simp only at ih ⊢
    omega
  | rightStep hm _ ih =>
    obtain ⟨v, c, _, hc, he⟩ := (mem_lRT G _ _ _ _).1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨_, h1, h2⟩ := he
    simp only at ih ⊢
    omega

end Inst

theorem lm_mem (B : Nat) (u v : Fin (2 * B + 2)) (c : Nat) :
    (v, c) ∈ (chainGame B).leftMoves u ↔ (0 < u.val ∧ u.val % 2 = 1) ∧ v.val = u.val - 1 ∧ c = 1 := by
  show (v, c) ∈ (if h : 0 < u.val ∧ u.val % 2 = 1 then
      [(⟨u.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le u.val 1) u.isLt⟩, 1)] else []) ↔ _
  split_ifs with h
  · simp [Prod.ext_iff, Fin.ext_iff, h]
  · constructor
    · intro hm
      simp at hm
    · intro hc
      exact absurd hc.1 h

theorem rm_mem (B : Nat) (u v : Fin (2 * B + 2)) (c : Nat) :
    (v, c) ∈ (chainGame B).rightMoves u ↔ (0 < u.val ∧ u.val % 2 = 0) ∧ v.val = u.val - 1 ∧ c = 0 := by
  show (v, c) ∈ (if h : 0 < u.val ∧ u.val % 2 = 0 then
      [(⟨u.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le u.val 1) u.isLt⟩, 0)] else []) ↔ _
  split_ifs with h
  · simp [Prod.ext_iff, Fin.ext_iff, h]
  · constructor
    · intro hm
      simp at hm
    · intro hc
      exact absurd hc.1 h

theorem part6 (B : Nat) : ∀ (m k : Nat) (hm : 2 * m + 1 < 2 * B + 2),
    LeftWinsBurned (chainGame B) ⟨2 * m + 1, hm⟩ k 0 ↔ m + 1 ≤ k := by
  intro m
  induction m with
  | zero =>
    intro k hm
    rw [LeftWinsBurned]
    constructor
    · rintro ⟨v, c, hmem, hc, _⟩
      rw [lm_mem] at hmem
      omega
    · intro hk
      refine ⟨⟨0, by omega⟩, 1, (lm_mem _ _ _ _).2 ⟨⟨by simp, by simp⟩, by simp, rfl⟩, hk,
        fun w d hmem _ => ?_⟩
      rw [rm_mem] at hmem
      simp at hmem
  | succ m ih =>
    intro k hm
    rw [LeftWinsBurned]
    constructor
    · rintro ⟨v, c, hmem, hc, hall⟩
      rw [lm_mem] at hmem
      obtain ⟨_, hv, rfl⟩ := hmem
      simp only at hv
      have h1 := hall ⟨2 * m + 1, by omega⟩ 0 ((rm_mem _ _ _ _).2 ⟨⟨by omega, by omega⟩, by simp <;> omega, rfl⟩) le_rfl
      have := (ih (k - 1) (by omega)).1 h1
      omega
    · intro hk
      refine ⟨⟨2 * m + 2, by omega⟩, 1, (lm_mem _ _ _ _).2 ⟨⟨by simp, by simp <;> omega⟩, by simp <;> omega, rfl⟩,
        by omega, fun w d hmem hd => ?_⟩
      obtain ⟨_, hw, rfl⟩ := (rm_mem _ _ _ _).1 hmem
      have hw' : w = ⟨2 * m + 1, by omega⟩ := Fin.ext (by simp at hw ⊢; omega)
      rw [hw']
      exact (ih (k - 1) (by omega)).2 (by omega)

end OMA.S_mo_99853

open OMA.S_mo_99853 in
theorem OMA.solution : type_of% @OMA.S_mo_99853.main := by
  refine ⟨fun G u bL bR => part1 G u bL bR, fun G u bL bR => part2 G u bL bR,
    fun G u bL bL' bR bR' h1 h2 h => part3 G (G.rank u + 1) u (Nat.lt_succ_self _) bL bL' bR bR' h1 h2 h,
    ?_, ?_, fun B m k hm => part6 B m k hm⟩
  · intro n G u v bL bR x y h
    exact part4 G _ _ h
  · intro n G u v bL bR x y h
    have := part5 G _ _ h
    simp only at this
    omega
