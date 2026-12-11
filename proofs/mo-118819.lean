import OMAStatements.S_mo_118819

open OMA.S_mo_118819

private lemma free_lim {G ι : Type*} [Group G] [Preorder ι] [IsDirected ι (· ≤ ·)]
    (X : ι → Type*) [∀ i, MulAction G (X i)] (map : ∀ {i j : ι}, i ≤ j → X i → X j)
    (hcomp : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : X i),
      map hjk (map hij x) = map (hij.trans hjk) x)
    (hmap : ∀ {i j : ι} (h : i ≤ j) (g : G) (x : X i), map h (g • x) = g • map h x)
    (hfree : ∀ i (g : G) (x : X i), g • x = x → g = 1)
    (g : G) (z : DirectLimit X map) (hz : directLimitSmul X map hmap g z = z) : g = 1 := by
  have heqv : Equivalence (DirectRel X map) :=
    ⟨fun a => ⟨a.1, le_refl _, le_refl _, rfl⟩,
     fun ⟨k, h₁, h₂, h⟩ => ⟨k, h₂, h₁, h.symm⟩,
     fun ⟨k, h₁, h₂, h⟩ ⟨l, h₃, h₄, h'⟩ => by
       obtain ⟨m, hk, hl⟩ := directed_of (· ≤ ·) k l
       refine ⟨m, h₁.trans hk, h₄.trans hl, ?_⟩
       dsimp only at h h' ⊢
       rw [← hcomp h₁ hk, h, hcomp h₂ hk, show h₂.trans hk = h₃.trans hl from rfl,
         ← hcomp h₃ hl, h', hcomp h₄ hl]⟩
  induction z using Quot.ind with
  | mk a =>
    obtain ⟨k, h₁, _, h⟩ := heqv.eqvGen_iff.mp (Quot.eqvGen_exact hz)
    exact hfree k g (map h₁ a.2) (hmap h₁ g a.2 ▸ h)

theorem OMA.solution : type_of% @OMA.S_mo_118819.main := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ _ X _ map _ hcomp hmap hfree g z hz
    exact free_lim X map hcomp hmap hfree g z hz
  · intro n U z hz
    refine free_lim (StiefelFrame n) (fun h => stiefelEmbed n h) ?_ ?_ ?_ U z hz
    · intro i j k hij hjk A
      refine Subtype.ext (Matrix.ext fun a b => ?_)
      simp only [stiefelEmbed, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    · intro i j h V A
      refine Subtype.ext (Matrix.ext fun a b => ?_)
      change (if hb : (b : ℕ) < i then (V.1 * A.1) a ⟨b, hb⟩ else 0) =
        (V.1 * (stiefelEmbed n h A).1) a b
      simp only [Matrix.mul_apply, stiefelEmbed, Matrix.of_apply]
      split_ifs <;> simp
    · intro k V A hVA
      have h : V.1 * A.1 = A.1 := congrArg Subtype.val hVA
      refine Subtype.ext ?_
      rw [← Matrix.mul_one V.1, ← A.2, ← Matrix.mul_assoc, h, A.2]
      rfl
