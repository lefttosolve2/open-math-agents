import OMAStatements.S_arxiv_2310_09857

/-!
# A countable locally finite reduction through simultaneous packings

Astra (OpenAI Codex), 12 December 2026. AI-generated work.
Question of Gut, Krill and Reich, arXiv:2310.09857.
See Hamann and Heuer, arXiv:2602.22912, Lemma 3.2, Theorem 4.2 and
Section 5. Their conditional equivalence in Theorem 5.1 motivates H4.

First retain only edges used by finite packings that escape every
finite set. This gives a locally finite graph on the natural numbers
even if the original graph has uncountable in-degrees. The two middle
questions no longer require any joining of paths. H4 has a separate
proof by finite reroutings with stabilized orders of visits.
-/

open Set OMA.S_arxiv_2310_09857

namespace OMA.R_arxiv_2310_09857_R1

universe u v

/-- Concentration alternative. The subgraph only needs reachability from
each anti-ray to each ray, which follows in a single end. Take the union
of the finite packings, use Hamann and Heuer Theorem 4.2, pigeonhole one
end, and use their Lemma 3.2. Add isolated vertices as needed. -/
def H1 : Prop :=
  ∀ G : Digraph ℕ, (∀ x, {y | G.Adj x y ∨ G.Adj y x}.Finite) →
    (∀ n : ℕ, HasDisjointDoubleRays G (Fin n)) →
    HasDisjointDoubleRays G ℕ ∨
    ∃ D : Digraph ℕ, (∀ x y, D.Adj x y → G.Adj x y) ∧
      (∀ f g : ℕ ↪ ℕ, (∀ a, D.Adj (f (a+1)) (f a)) → (∀ b, D.Adj (g b) (g (b+1))) →
        ∀ B : Set ℕ, B.Finite → ∃ a b, f a ∉ B ∧ g b ∉ B ∧
          Relation.ReflTransGen (fun x y => x ∉ B ∧ y ∉ B ∧ D.Adj x y) (f a) (g b)) ∧
      (∀ n : ℕ, ∃ v : ((Fin n ⊕ Fin n) × ℕ) ↪ ℕ,
        (∀ (i : Fin n) a, D.Adj (v (.inl i,a)) (v (.inl i,a+1))) ∧
        (∀ (j : Fin n) a, D.Adj (v (.inr j,a+1)) (v (.inr j,a))))

/-- From balanced finite packings get any finite number of rays together
with infinitely many anti-rays. Compare Problem 5.2. -/
def H2 : Prop :=
  ∀ G : Digraph ℕ, (∀ x, {y | G.Adj x y ∨ G.Adj y x}.Finite) →
    let pack := fun (ι κ : Type) =>
      ∃ v : ((ι ⊕ κ) × ℕ) ↪ ℕ,
        (∀ (i : ι) a, G.Adj (v (.inl i,a)) (v (.inl i,a+1))) ∧
        (∀ (j : κ) a, G.Adj (v (.inr j,a+1)) (v (.inr j,a)))
    (∀ n : ℕ, pack (Fin n) (Fin n)) → ∀ m : ℕ, pack (Fin m) ℕ

/-- Grow the other side while keeping both families disjoint.
Compare Problem 5.3. -/
def H3 : Prop :=
  ∀ G : Digraph ℕ, (∀ x, {y | G.Adj x y ∨ G.Adj y x}.Finite) →
    let pack := fun (ι κ : Type) =>
      ∃ v : ((ι ⊕ κ) × ℕ) ↪ ℕ,
        (∀ (i : ι) a, G.Adj (v (.inl i,a)) (v (.inl i,a+1))) ∧
        (∀ (j : κ) a, G.Adj (v (.inr j,a+1)) (v (.inr j,a)))
    (∀ m : ℕ, pack (Fin m) ℕ) → pack ℕ ℕ

/-- Joining needs only pairwise reachability off every finite set, with
no conditions on how the different pairs are linked to one another. -/
def H4 : Prop :=
  ∀ (G : Digraph ℕ) (v : (ℕ × Bool) → ℕ → ℕ),
    (∀ i j a b, v i a = v j b → i = j ∧ a = b) →
    (∀ i a, if i.2 then G.Adj (v i a) (v i (a+1)) else G.Adj (v i (a+1)) (v i a)) →
    (∀ i : ℕ, ∀ B : Set ℕ, B.Finite → ∃ a b, v (i,false) a ∉ B ∧ v (i,true) b ∉ B ∧
      Relation.ReflTransGen (fun x y => x ∉ B ∧ y ∉ B ∧ G.Adj x y)
        (v (i,false) a) (v (i,true) b)) →
    HasDisjointDoubleRays G ℕ

theorem transfer {V : Type u} {W : Type v} {G : Digraph V} {D : Digraph W}
    (e : V ↪ W) (sub : ∀ x y, G.Adj x y → D.Adj (e x) (e y))
    (h : HasDisjointDoubleRays G ℕ) : HasDisjointDoubleRays D ℕ := by
  obtain ⟨p,edge,free⟩ := h
  refine ⟨fun i => (p i).trans e,fun i x y r => sub _ _ (edge i x y r),?_⟩
  intro i j ne
  apply disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨b,eq⟩
  exact disjoint_left.mp (free ne) (mem_range_self a) ⟨b,e.injective eq⟩

/-- Number exactly the vertices occurring in the chosen finite packings. -/
theorem number {V : Type u} {G : Digraph V}
    (h : ∀ n : ℕ, HasDisjointDoubleRays G (Fin n)) :
    ∃ (D : Digraph ℕ) (e : ℕ ↪ V), (∀ x y, D.Adj x y → G.Adj (e x) (e y)) ∧
      ∀ n : ℕ, HasDisjointDoubleRays D (Fin n) := by
  classical
  unfold HasDisjointDoubleRays at h
  choose p edge free using h
  let t : (Σ n : ℕ, Fin n × ℤ) → V := fun x => p x.1 x.2.1 x.2.2
  let X := range t
  let inc (n) (i : Fin n) (a : ℤ) : X := ⟨p n i a,⟨⟨n,i,a⟩,rfl⟩⟩
  have inj (n) (i : Fin n) : Function.Injective (inc n i) :=
    fun _ _ eq => (p n i).injective (congrArg Subtype.val eq)
  let : Encodable X := (countable_range t).toEncodable
  let : Infinite X := Infinite.of_injective _ (inj 1 0)
  let : Denumerable X := Denumerable.ofEncodableOfInfinite X
  let code := Denumerable.eqv X
  let e : ℕ ↪ V := code.symm.toEmbedding.trans (Function.Embedding.subtype X)
  let D : Digraph ℕ := ⟨fun a b => G.Adj (e a) (e b)⟩
  have val (n) (i : Fin n) (x : ℤ) : e (code (inc n i x)) = p n i x :=
    congrArg Subtype.val (code.symm_apply_apply _)
  refine ⟨D,e,fun _ _ r => r,fun n =>
    ⟨fun i => ⟨code ∘ inc n i,code.injective.comp (inj n i)⟩,?_,?_⟩⟩
  · intro i x y r
    change G.Adj (e (code (inc n i x))) (e (code (inc n i y)))
    rw [val,val]
    exact edge n i x y r
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,eq⟩
    exact disjoint_left.mp (free n ne) (mem_range_self a)
      ⟨b,congrArg Subtype.val (code.injective eq)⟩

theorem escape {G : Digraph ℕ} (h : ∀ n : ℕ, HasDisjointDoubleRays G (Fin n))
    (s : Finset ℕ) (n : ℕ) :
    ∃ p : Fin n → ℤ ↪ ℕ, (∀ i a, G.Adj (p i a) (p i (a+1))) ∧
      Pairwise (fun i j => Disjoint (range (p i)) (range (p j))) ∧
      ∀ i a, p i a ∉ s := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    obtain ⟨p,e,f⟩ := h n
    exact ⟨p,fun i a => e i _ _ rfl,f,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨p,e,f,ok⟩ := ih (n+1)
    have avoid : ∃ b : Fin (n+1), ∀ i, i ≠ b → x ∉ range (p i) := by
      by_cases u : ∃ i, x ∈ range (p i)
      · obtain ⟨i,hi⟩ := u
        exact ⟨i,fun j ne hj => disjoint_left.mp (f ne) hj hi⟩
      exact ⟨0,fun j _ hj => u ⟨j,hj⟩⟩
    obtain ⟨b,hb⟩ := avoid
    refine ⟨fun i => p (b.succAbove i),fun i => e _,fun _ _ ne =>
      f (Fin.succAbove_right_injective.ne ne),fun i a => ?_⟩
    rw [Finset.mem_insert]
    exact not_or.mpr ⟨fun r => hb _ (b.succAbove_ne i) ⟨a,r⟩,ok _ _⟩


/-- A single lane has at most two neighbors at a vertex. -/
theorem along (f : ℤ ↪ ℕ) (x : ℕ) :
    {y | (∃ a, f a = x ∧ f (a+1) = y) ∨ (∃ a, f a = y ∧ f (a+1) = x)}.Finite := by
  by_cases m : x ∈ range f
  · obtain ⟨i,rfl⟩ := m
    apply (finite_singleton (f (i-1)) |>.insert (f (i+1))).subset
    rintro y (⟨a,e,rfl⟩|⟨a,rfl,e⟩)
    · exact .inl (by rw [f.injective e])
    · exact .inr (congrArg f (by have := f.injective e; omega))
  apply finite_empty.subset
  rintro y (⟨a,e,_⟩|⟨a,_,e⟩)
  · exact (m ⟨a,e⟩).elim
  · exact (m ⟨_,e⟩).elim

theorem sparse {G : Digraph ℕ} (h : ∀ n : ℕ, HasDisjointDoubleRays G (Fin n)) :
    ∃ D : Digraph ℕ, (∀ x y, D.Adj x y → G.Adj x y) ∧
      (∀ x, {y | D.Adj x y ∨ D.Adj y x}.Finite) ∧
      ∀ n : ℕ, HasDisjointDoubleRays D (Fin n) := by
  choose p edge free far using fun n => escape h (Finset.range n) n
  let D : Digraph ℕ :=
    ⟨fun x y => ∃ n i a, p n i a = x ∧ p n i (a+1) = y⟩
  have bound (n) (i : Fin n) (a) : n ≤ p n i a :=
    le_of_not_gt fun u => far _ _ _ (Finset.mem_range.mpr u)
  refine ⟨D,?_,?_,?_⟩
  · rintro _ _ ⟨n,i,a,rfl,rfl⟩
    exact edge n i a
  · intro x
    refine ((finite_Iic x).biUnion (fun n _ => finite_iUnion fun i =>
      along (p n i) x)).subset ?_
    rintro y (⟨n,i,a,e,rfl⟩|⟨n,i,a,rfl,e⟩)
    · exact mem_biUnion (show n ∈ Iic x by rw [← e]; exact bound n i _)
        (mem_iUnion.mpr ⟨i,.inl ⟨_,e,rfl⟩⟩)
    · exact mem_biUnion (show n ∈ Iic x by rw [← e]; exact bound n i _)
        (mem_iUnion.mpr ⟨i,.inr ⟨_,rfl,e⟩⟩)
  · exact fun n => ⟨p n,fun i a b e => ⟨n,i,a,rfl,congrArg (p n i) (Eq.symm e)⟩,free n⟩

theorem assemble (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {G : Digraph ℕ} (loc : ∀ x, {y | G.Adj x y ∨ G.Adj y x}.Finite)
    (h : ∀ n : ℕ, HasDisjointDoubleRays G (Fin n)) :
    HasDisjointDoubleRays G ℕ := by
  rcases h1 G loc h with yes|⟨D,sub,connect,pack⟩
  · exact yes
  have lf (x) : {y | D.Adj x y ∨ D.Adj y x}.Finite :=
    (loc x).subset (fun _ e => Or.imp (sub _ _) (sub _ _) e)
  obtain ⟨v,hp,hn⟩ := h3 D lf (h2 D lf pack)
  let sign : ℕ × Bool → ℕ ⊕ ℕ := fun i => if i.2 then .inl i.1 else .inr i.1
  let w (i : ℕ × Bool) (a : ℕ) := v (sign i,a)
  have inj (i j a b) (eq : w i a = w j b) : i = j ∧ a = b := by
    obtain ⟨s,t⟩ := Prod.mk.inj (v.injective eq)
    exact ⟨by obtain ⟨i,_|_⟩ := i <;> obtain ⟨j,_|_⟩ := j <;>
      simp [sign] at s ⊢ <;> assumption,t⟩
  apply transfer (Function.Embedding.refl ℕ) sub
  apply h4 D w inj
  · rintro ⟨i,_|_⟩ a
    · exact hn i a
    · exact hp i a
  · intro i
    exact connect ⟨w (i,false),fun _ _ e => (inj _ _ _ _ e).2⟩
      ⟨w (i,true),fun _ _ e => (inj _ _ _ _ e).2⟩ (hn i) (hp i)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2310_09857.main := by
  intro h1 h2 h3 h4 V G h
  obtain ⟨D,e,sub,finite⟩ := number h
  obtain ⟨E,sub',loc,many⟩ := sparse finite
  exact transfer e (fun x y r => sub x y (sub' x y r)) (assemble h1 h2 h3 h4 loc many)

end OMA.R_arxiv_2310_09857_R1
