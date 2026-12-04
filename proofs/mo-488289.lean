import OMAStatements.S_mo_488289
universe u
open OMA.S_mo_488289
namespace OMAAux_S_mo_488289

theorem main_aux :
    (∀ (T : ℕ → Type u) (parent : ∀ n, T (n + 1) → T n),
      Pruned parent → ∀ x : Sigma T, ¬ Acc (Child parent) x) ∧
    (DependentChoice.{u} ↔
      ∀ (T : ℕ → Type u) (parent : ∀ n, T (n + 1) → T n) (root : T 0),
        (∀ t : T 0, t = root) → Pruned parent →
        ∃ b : ∀ n, T n, b 0 = root ∧ ∀ n, parent n (b (n + 1)) = b n)  := by
  refine ⟨fun T parent hp x hx => ?_, ?_, ?_⟩
  · induction hx with
    | intro x _ ih =>
      obtain ⟨n, v⟩ := x
      obtain ⟨y, hy⟩ := hp n v
      exact ih ⟨n+1, y⟩ ⟨n, y, rfl, by rw [hy]⟩
  · intro dc T parent root huniq hp
    have total : ∀ x : Sigma T, ∃ y, Child parent y x := by
      rintro ⟨n, v⟩
      obtain ⟨y, hy⟩ := hp n v
      exact ⟨⟨n+1, y⟩, n, y, rfl, by rw [hy]⟩
    obtain ⟨f, f0, hf⟩ := dc (Sigma T) (fun a b => Child parent b a) total ⟨0, root⟩
    have lev : ∀ n, ∃ v : T n, f n = ⟨n, v⟩ := by
      intro n
      induction n with
      | zero => exact ⟨root, f0⟩
      | succ n ih =>
        obtain ⟨v, hv⟩ := ih
        obtain ⟨m, z, h1, h2⟩ := hf n
        rw [hv] at h2
        obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp h2
        exact ⟨z, h1⟩
    choose b hb using lev
    refine ⟨b, huniq _, fun n => ?_⟩
    obtain ⟨m, z, h1, h2⟩ := hf n
    rw [hb] at h1 h2
    obtain ⟨hm, hz⟩ := Sigma.mk.inj_iff.mp h1
    have : n = m := Nat.succ_injective hm
    subst this
    obtain ⟨_, hz2⟩ := Sigma.mk.inj_iff.mp h2
    rw [eq_of_heq hz]
    exact (eq_of_heq hz2).symm
  · intro h α r htot a
    let T : ℕ → Type u := fun n =>
      {l : Fin (n+1) → α // l 0 = a ∧ ∀ i : Fin n, r (l i.castSucc) (l i.succ)}
    let parent : ∀ n, T (n+1) → T n := fun n l =>
      ⟨fun i => l.1 i.castSucc, l.2.1, fun i => by
        have h2 := l.2.2 i.castSucc
        rwa [Fin.succ_castSucc] at h2⟩
    let root : T 0 := ⟨fun _ => a, rfl, fun i => i.elim0⟩
    have huniq : ∀ t : T 0, t = root := by
      intro t
      apply Subtype.ext
      funext i
      have : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [this]
      exact t.2.1
    have pruned : Pruned parent := by
      intro n x
      obtain ⟨y, hy⟩ := htot (x.1 (Fin.last n))
      have z0 : (Fin.snoc (α := fun _ => α) x.1 y : Fin (n+2) → α) 0 = a := by
        exact (Fin.snoc_castSucc (α := fun _ => α) y x.1 (0 : Fin (n+1))).trans x.2.1
      have zr : ∀ i : Fin (n+1), r ((Fin.snoc (α := fun _ => α) x.1 y : Fin (n+2) → α) i.castSucc)
          ((Fin.snoc (α := fun _ => α) x.1 y : Fin (n+2) → α) i.succ) := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          exact hy
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact x.2.2 j
      refine ⟨⟨Fin.snoc (α := fun _ => α) x.1 y, z0, zr⟩, ?_⟩
      apply Subtype.ext
      funext i
      exact Fin.snoc_castSucc (α := fun _ => α) y x.1 i
    obtain ⟨b, _, hb⟩ := h T parent root huniq pruned
    refine ⟨fun n => (b n).1 (Fin.last n), (b 0).2.1, fun n => ?_⟩
    have h1 := (b (n+1)).2.2 (Fin.last n)
    rw [Fin.succ_last] at h1
    have h2 : (b (n+1)).1 (Fin.last n).castSucc = (b n).1 (Fin.last n) :=
      congrFun (congrArg Subtype.val (hb n)) (Fin.last n)
    rwa [h2] at h1
end OMAAux_S_mo_488289

theorem OMA.solution : type_of% @OMA.S_mo_488289.main := by exact @OMAAux_S_mo_488289.main_aux
