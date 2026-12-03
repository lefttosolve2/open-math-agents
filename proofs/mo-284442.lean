import OMAStatements.S_mo_284442
namespace OMA.X_mo_284442

open OMA.S_mo_284442
open FreeGroup SimpleGraph

private abbrev Letter := Bool × Bool
private abbrev C := Multiplicative (ZMod 2)
private abbrev G := FreeGroup Bool × C
private def bit : C := Multiplicative.ofAdd 1
private def gen (c : Letter) (e : C) : G := (FreeGroup.mk [c], e)

private theorem bit_ne : bit ≠ 1 := by decide
private theorem bit_inv : bit⁻¹ = bit := by decide
private theorem bit_two (i : C) : i = 1 ∨ i = bit := by
  exact (show ∀ i : C, i = 1 ∨ i = bit from by decide) i

private def generators : Finset G :=
  ((Finset.univ : Finset Letter).image (fun c => gen c 1)) ∪
  (((Finset.univ : Finset Bool).image (fun b => gen (true, b) bit)) ∪ {(1, bit)})

private theorem mem_generators (g : G) :
    g ∈ generators ↔ (∃ c, g = gen c 1) ∨ (∃ b, g = gen (true, b) bit) ∨ g = (1, bit) := by
  simp [generators, eq_comm] <;> tauto

private theorem gen_word (c : Letter) (e : C) : (gen c e).1.toWord = [c] := by
  simp [gen, toWord_mk]

private theorem gen_one_mem (c : Letter) : gen c 1 ∈ generators :=
  (mem_generators _).mpr (Or.inl ⟨c, rfl⟩)

private theorem gen_bit_mem (b : Bool) : gen (true, b) bit ∈ generators :=
  (mem_generators _).mpr (Or.inr (Or.inl ⟨b, rfl⟩))

private theorem central_mem : ((1, bit) : G) ∈ generators :=
  (mem_generators _).mpr (Or.inr (Or.inr rfl))

private theorem gen_inv (c : Letter) (e : C) : (gen c e)⁻¹ = gen (c.1, !c.2) e⁻¹ := by
  simp [gen, inv_mk, invRev]

private theorem generators_symm (g : G) (hg : g ∈ generators) : g⁻¹ ∈ generators := by
  rcases (mem_generators _).mp hg with ⟨c, rfl⟩ | ⟨b, rfl⟩ | rfl
  · simpa [gen_inv] using gen_one_mem (c.1, !c.2)
  · simpa [gen_inv, bit_inv] using gen_bit_mem (!b)
  · simpa [bit_inv] using central_mem

private theorem generator_ne_one {g : G} (hg : g ∈ generators) : g ≠ 1 := by
  rcases (mem_generators _).mp hg with ⟨c, rfl⟩ | ⟨b, rfl⟩ | rfl
  · intro hh
    have h := congrArg (fun v : G => v.1.toWord) hh
    simp [gen_word] at h
  · exact fun h => bit_ne (congrArg Prod.snd h)
  · exact fun h => bit_ne (congrArg Prod.snd h)

private abbrev gr : SimpleGraph G := cayleyGraph generators

private theorem steps_of_walk {x y : G} (p : gr.Walk x y) :
    ∃ l : List G, l.prod = x⁻¹ * y ∧ l.length = p.length ∧
      ∀ g ∈ l, g ∈ generators := by
  induction p with
  | nil => exact ⟨[], (inv_mul_cancel _).symm, rfl, by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨l, hl, hlen, hm⟩ := ih
    refine ⟨(u⁻¹ * v) :: l, ?_, by simp [hlen], ?_⟩
    · simp [hl, mul_assoc]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rcases h.2 with hd | hd
        · exact hd
        · simpa [mul_inv_rev] using generators_symm _ hd
      · exact hm _ hg

private theorem walk_of_steps (x : G) (l : List G) (hl : ∀ g ∈ l, g ∈ generators) :
    ∃ p : gr.Walk x (x * l.prod), p.length = l.length := by
  induction l generalizing x with
  | nil =>
    simpa using (show ∃ p : gr.Walk x x, p.length = 0 from ⟨.nil, rfl⟩)
  | cons a l ih =>
    obtain ⟨p, hp⟩ := ih (x * a) (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    have hm := hl a (List.mem_cons_self)
    have ha : gr.Adj x (x * a) := by
      refine ⟨?_, Or.inl ?_⟩
      · intro h
        exact generator_ne_one hm (by simpa using congrArg (x⁻¹ * ·) h.symm)
      · simpa using hm
    have he : (x * a) * l.prod = x * (a :: l).prod := by rw [List.prod_cons, mul_assoc]
    exact ⟨(.cons ha p : gr.Walk x ((x * a) * l.prod)).copy rfl he,
      by simp only [Walk.length_copy, Walk.length_cons, hp, List.length_cons]⟩

private def zeroLift (l : List Letter) : List G := l.map fun c => gen c 1

private theorem zeroLift_prod (l : List Letter) : (zeroLift l).prod = (FreeGroup.mk l, 1) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change gen c 1 * (zeroLift l).prod = _
    simp [ih, gen, mul_mk]

private theorem zeroLift_mem (l : List Letter) :
    ∀ g ∈ zeroLift l, g ∈ generators := by
  intro g hg
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
  exact gen_one_mem c

private theorem lift_bound (g : G) :
    ∃ l : List G, l.prod = g ∧ l.length ≤ g.1.norm + 1 ∧
      ∀ a ∈ l, a ∈ generators := by
  let w := g.1.toWord
  rcases bit_two g.2 with h | h
  · refine ⟨zeroLift w, ?_, ?_, zeroLift_mem w⟩
    · rw [zeroLift_prod, mk_toWord, ← h]
    · simp [zeroLift, w, FreeGroup.norm]
  · refine ⟨(1, bit) :: zeroLift w, ?_, ?_, ?_⟩
    · simpa [zeroLift_prod, w, mk_toWord] using (Prod.ext rfl h.symm : (g.1, bit) = g)
    · simp [zeroLift, w, FreeGroup.norm]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact central_mem
      · exact zeroLift_mem w a ha

private theorem lift_exact (g : G)
    (hg : g.2 = 1 ∨ ∃ c ∈ g.1.toWord, c.1 = true) :
    ∃ l : List G, l.prod = g ∧ l.length = g.1.norm ∧
      ∀ a ∈ l, a ∈ generators := by
  rcases bit_two g.2 with h | h
  · refine ⟨zeroLift g.1.toWord, ?_, by simp [zeroLift, FreeGroup.norm], zeroLift_mem _⟩
    rw [zeroLift_prod, mk_toWord, ← h]
  · obtain ⟨⟨b, v⟩, hc, hb⟩ := hg.resolve_left (h ▸ bit_ne)
    change b = true at hb
    subst b
    obtain ⟨u, w, he⟩ := List.mem_iff_append.mp hc
    refine ⟨zeroLift u ++ gen (true, v) bit :: zeroLift w, ?_, ?_, ?_⟩
    · have he' : FreeGroup.mk (u ++ (true, v) :: w) = g.1 := he ▸ mk_toWord
      simpa [gen, zeroLift_prod, mul_mk, he'] using (Prod.ext rfl h.symm : (g.1, bit) = g)
    · simp [zeroLift, FreeGroup.norm, he]
    · intro a ha
      rcases List.mem_append.mp ha with hh | hh
      · exact zeroLift_mem _ _ hh
      · rcases List.mem_cons.mp hh with rfl | hh
        · exact gen_bit_mem v
        · exact zeroLift_mem _ _ hh

private theorem connected : gr.Connected := by
  refine ⟨?_⟩
  intro x y
  obtain ⟨l, hl, _, hm⟩ := lift_bound (x⁻¹ * y)
  obtain ⟨p, _⟩ := walk_of_steps x l hm
  rw [hl, mul_inv_cancel_left] at p
  exact ⟨p⟩

private def pdist (x y : G) : ℕ := (x.1⁻¹ * y.1).norm

private theorem dist_upper (x y : G) : gr.dist x y ≤ pdist x y + 1 := by
  obtain ⟨l, hl, hlen, hm⟩ := lift_bound (x⁻¹ * y)
  obtain ⟨p, hp⟩ := walk_of_steps x l hm
  have he : x * l.prod = y := by rw [hl, mul_inv_cancel_left]
  exact (SimpleGraph.dist_le (p.copy rfl he)).trans (by simpa [hp, pdist] using hlen)

private theorem exact_upper (x y : G)
    (h : (x⁻¹ * y).2 = 1 ∨ ∃ c ∈ (x.1⁻¹ * y.1).toWord, c.1 = true) :
    gr.dist x y ≤ pdist x y := by
  obtain ⟨l, hl, hlen, hm⟩ := lift_exact (x⁻¹ * y) h
  obtain ⟨p, hp⟩ := walk_of_steps x l hm
  have he : x * l.prod = y := by rw [hl, mul_inv_cancel_left]
  exact (SimpleGraph.dist_le (p.copy rfl he)).trans (by simpa [hp, pdist] using hlen.le)

private def wordOfSteps (l : List G) : List Letter := l.flatMap fun g => g.1.toWord

private theorem wordOfSteps_mk (l : List G) : FreeGroup.mk (wordOfSteps l) = l.prod.1 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change FreeGroup.mk (g.1.toWord ++ wordOfSteps l) = (g * l.prod).1
    rw [← mul_mk, mk_toWord, ih, Prod.fst_mul]

private theorem stepWord_length (l : List G) (hl : ∀ g ∈ l, g ∈ generators) :
    (wordOfSteps l).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have hg := (mem_generators g).mp (hl g (List.mem_cons_self))
    have htail := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    change (g.1.toWord ++ wordOfSteps l).length ≤ l.length + 1
    rw [List.length_append]
    rcases hg with ⟨c, rfl⟩ | ⟨b, rfl⟩ | rfl
    · rw [gen_word]; simp; omega
    · rw [gen_word]; simp; omega
    · change 0 + _ ≤ _; omega

private theorem stepWord_guard (l : List G) (hl : ∀ g ∈ l, g ∈ generators)
    (hlen : (wordOfSteps l).length = l.length)
    (ha : ∀ c ∈ wordOfSteps l, c.1 = false) : l.prod.2 = 1 := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have hm := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    have hle := stepWord_length l hm
    change (g.1.toWord ++ wordOfSteps l).length = l.length + 1 at hlen
    rw [List.length_append] at hlen
    have ht : ∀ c ∈ wordOfSteps l, (c : Letter).1 = false :=
      fun c hc => ha c (List.mem_append_right _ hc)
    rcases (mem_generators g).mp (hl g (List.mem_cons_self)) with ⟨c, rfl⟩ | ⟨b, rfl⟩ | rfl
    · rw [gen_word] at hlen
      have hh : (wordOfSteps l).length = l.length := by simp at hlen; omega
      simp [gen, ih hm hh ht]
    · have hmem : (true, b) ∈ (gen (true, b) bit).1.toWord := by rw [gen_word]; simp
      have hbad := ha (true, b) (List.mem_append_left _ hmem)
      contradiction
    · change 0 + _ = _ at hlen
      omega

private theorem dist_lower (x y : G) : pdist x y ≤ gr.dist x y := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist x y
  obtain ⟨l, hl, hn, hm⟩ := steps_of_walk p
  have hh := (norm_mk_le (L₁ := wordOfSteps l)).trans (stepWord_length l hm)
  rw [wordOfSteps_mk, hl, hn, hp] at hh
  exact hh

private theorem exact_guard (x y : G) (h : gr.dist x y = pdist x y)
    (ha : ∀ c ∈ (x.1⁻¹ * y.1).toWord, c.1 = false) : (x⁻¹ * y).2 = 1 := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist x y
  obtain ⟨l, hl, hn, hm⟩ := steps_of_walk p
  have hlen : (FreeGroup.mk (wordOfSteps l)).norm = l.length := by
    rw [wordOfSteps_mk, hl, hn, hp, h]
    rfl
  have hre : FreeGroup.reduce (wordOfSteps l) = wordOfSteps l := by
    apply FreeGroup.reduce.red.sublist.eq_of_length_le
    exact (stepWord_length l hm).trans_eq hlen.symm
  rw [← hl]
  apply stepWord_guard l hm ?_ ?_
  · rw [← hlen]
    exact congrArg List.length hre.symm
  · intro c hc
    apply ha c
    rw [show x.1⁻¹ * y.1 = l.prod.1 from congrArg Prod.fst hl.symm,
      ← wordOfSteps_mk, toWord_mk, hre]
    exact hc

private theorem generates : Subgroup.closure (generators : Set G) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨l, rfl, _, hm⟩ := lift_bound g
  exact Subgroup.list_prod_mem _ fun a ha => Subgroup.subset_closure (hm a ha)

private def common : List Letter → List Letter → ℕ
  | a :: x, b :: y => if a = b then common x y + 1 else 0
  | _, _ => 0

private theorem common_symm (x y : List Letter) : common x y = common y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih => cases y <;> simp [common, ih, eq_comm]

private theorem common_triangle (x y z : List Letter) :
    min (common x y) (common y z) ≤ common x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp [common]
  | cons a x ih =>
    cases y with
    | nil => simp [common]
    | cons b y =>
      cases z with
      | nil => simp [common]
      | cons c z =>
        by_cases hab : a = b <;> by_cases hbc : b = c
        · subst_vars
          simp only [common, ↓reduceIte]
          have h := ih y z
          omega
        · simp [common, hab, hbc]
        · simp [common, hab]
        · simp [common, hab]

private theorem inverse_reduced {w : List Letter} (h : IsReduced w) : IsReduced (invRev w) := by
  rw [isReduced_iff_reduce_eq, reduce_invRev, h.reduce_eq]

private theorem tail_reduced {a : Letter} {w : List Letter} (h : IsReduced (a :: w)) :
    IsReduced w := by
  cases w with
  | nil => exact FreeGroup.IsReduced.nil
  | cons b w => exact (isReduced_cons_cons.mp h).2

private theorem norm_common (x y : List Letter) (hx : IsReduced x) (hy : IsReduced y) :
    ((FreeGroup.mk x)⁻¹ * FreeGroup.mk y).norm + 2 * common x y =
      x.length + y.length := by
  induction x generalizing y with
  | nil =>
    cases y <;> simp [common, FreeGroup.norm, toWord_mk, hy.reduce_eq]
  | cons a x ih =>
    cases y with
    | nil =>
      rw [show FreeGroup.mk ([] : List Letter) = 1 from rfl, mul_one, norm_inv_eq,
        FreeGroup.norm, toWord_mk, hx.reduce_eq]
      simp [common]
    | cons b y =>
      by_cases h : a = b
      · subst b
        have hcancel : (FreeGroup.mk (a :: x))⁻¹ * FreeGroup.mk (a :: y) =
            (FreeGroup.mk x)⁻¹ * FreeGroup.mk y := by
          rw [show a :: x = [a] ++ x from rfl, show a :: y = [a] ++ y from rfl,
            ← mul_mk, ← mul_mk]
          group
        change ( (FreeGroup.mk (a :: x))⁻¹ * FreeGroup.mk (a :: y)).norm + _ = _
        rw [hcancel]
        simp only [common, ↓reduceIte, List.length_cons]
        have hh := ih y (tail_reduced hx) (tail_reduced hy)
        omega
      · have hr := inverse_reduced hx
        rw [invRev_cons] at hr
        have hr' : IsReduced (invRev [a] ++ b :: y) := by
          rcases a with ⟨af, as⟩
          rcases b with ⟨bf, bs⟩
          change IsReduced ((af, !as) :: (bf, bs) :: y)
          rw [isReduced_cons_cons]
          refine ⟨?_, hy⟩
          intro hf
          change af = bf at hf
          subst bf
          cases as <;> cases bs <;> simp_all
        have hs := hr.append_overlap hr' (by simp [invRev])
        rw [← invRev_cons] at hs
        change ( (FreeGroup.mk (a :: x))⁻¹ * FreeGroup.mk (b :: y)).norm + _ = _
        rw [inv_mk, mul_mk, FreeGroup.norm, toWord_mk, hs.reduce_eq]
        simp [common, h]

private theorem projected_formula (x y : G) :
    pdist x y + 2 * common x.1.toWord y.1.toWord = x.1.norm + y.1.norm := by
  simpa [pdist, FreeGroup.norm, mk_toWord] using
    norm_common x.1.toWord y.1.toWord isReduced_toWord isReduced_toWord

private theorem projected_four (a b c d : G) :
    pdist a b + pdist c d ≤
      max (pdist a c + pdist b d) (pdist a d + pdist b c) := by
  let W := fun x : G => x.1.toWord
  have hh₁ := common_triangle (W a) (W c) (W b)
  have hh₂ := common_triangle (W a) (W d) (W b)
  have hh₃ := common_triangle (W c) (W a) (W d)
  have hh₄ := common_triangle (W c) (W b) (W d)
  rw [common_symm (W c) (W b)] at hh₁
  rw [common_symm (W d) (W b)] at hh₂
  rw [common_symm (W c) (W a)] at hh₃
  rw [common_symm (W c) (W b)] at hh₄
  have hcomb :
      min (common (W a) (W c) + common (W b) (W d))
          (common (W a) (W d) + common (W b) (W c))
        ≤ common (W a) (W b) + common (W c) (W d) := by
    simp only [min_le_iff] at *
    omega
  dsimp [W] at hcomb
  have hab := projected_formula a b
  have hac := projected_formula a c
  have had := projected_formula a d
  have hbc := projected_formula b c
  have hbd := projected_formula b d
  have hcd := projected_formula c d
  simp only [min_le_iff] at hcomb
  omega

private theorem hyperbolic : FourPointHyperbolic gr := by
  refine ⟨2, fun a b c d => ?_⟩
  have h := projected_four a b c d
  have h1 := dist_upper a b
  have h2 := dist_upper c d
  have h3 := dist_lower a c
  have h4 := dist_lower b d
  have h5 := dist_lower a d
  have h6 := dist_lower b c
  omega

private def aLetter : Letter := (false, true)
private def bLetter : Letter := (true, true)

private def words (n : ℕ) : List Letter := bLetter :: List.replicate n aLetter ++ [bLetter]

private def root (e : C) : G := gen bLetter e
private def endpoint (n : ℕ) : G := (FreeGroup.mk (words n), 1)

private theorem word_of_positive (l : List Letter) (h : ∀ c ∈ l, c.2 = true) :
    (FreeGroup.mk l).toWord = l := by
  rw [toWord_mk, ← isReduced_iff_reduce_eq, FreeGroup.IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b u v hh _
  have ha : a ∈ l := by simp [hh]
  have hb : b ∈ l := by simp [hh]
  exact (h a ha).trans (h b hb).symm

private theorem word_endpoint (n : ℕ) : (endpoint n).1.toWord = words n := by
  apply word_of_positive
  intro c hc
  simp [words, aLetter, bLetter, List.mem_replicate] at hc
  rcases hc with rfl | ⟨_, rfl⟩ | rfl <;> rfl

private theorem words_length (n : ℕ) : (words n).length = n + 2 := by
  simp [words]

private theorem word_tail_from_root (e : C) (z : G) {l : List Letter}
    (hz : z.1.toWord = bLetter :: l) : ((root e).1⁻¹ * z.1).toWord = l := by
  have hred : IsReduced (bLetter :: l) := hz ▸ isReduced_toWord
  have heq : z.1 = (root e).1 * FreeGroup.mk l := by
    rw [root, gen, ← mk_toWord (x := z.1), hz]
    exact (mul_mk (L₁ := [bLetter]) (L₂ := l)).symm
  rw [heq, inv_mul_cancel_left, toWord_mk, (tail_reduced hred).reduce_eq]

private theorem dist_root (e : C) : gr.dist 1 (root e) = 1 := by
  have hr : root e ∈ generators := by
    rcases bit_two e with rfl | rfl
    · exact gen_one_mem bLetter
    · exact gen_bit_mem true
  apply SimpleGraph.dist_eq_one_iff_adj.mpr
  refine ⟨(generator_ne_one hr).symm, Or.inl ?_⟩
  simpa using hr

private theorem dist_endpoint (n : ℕ) : gr.dist 1 (endpoint n) = n + 2 := by
  have hh : pdist 1 (endpoint n) = n + 2 := by
    simp [pdist, FreeGroup.norm, word_endpoint, words_length]
  have hu := exact_upper 1 (endpoint n) (Or.inl (by simp [endpoint]))
  exact hh ▸ le_antisymm hu (dist_lower 1 (endpoint n))

private theorem endpoint_in_cone (e : C) (n : ℕ) : endpoint n ∈ cone gr (root e) := by
  have ht := word_tail_from_root e (endpoint n) (word_endpoint n)
  have hp : pdist (root e) (endpoint n) = n + 1 := by
    simp [pdist, FreeGroup.norm, ht]
  have hu : gr.dist (root e) (endpoint n) ≤ pdist (root e) (endpoint n) := by
    apply exact_upper
    right
    exact ⟨bLetter, by rw [ht]; simp, rfl⟩
  have he := le_antisymm hu (dist_lower (root e) (endpoint n))
  change gr.dist 1 (root e) + gr.dist (root e) (endpoint n) = gr.dist 1 (endpoint n)
  rw [dist_root e, he, hp, dist_endpoint]
  omega

private theorem prefix_words {u : List Letter} {n : ℕ} (h : u <+: words n) :
    u = words n ∨ u = [] ∨ ∃ l, u = bLetter :: l ∧ ∀ c ∈ l, c.1 = false := by
  have htake := List.prefix_iff_eq_take.mp h
  by_cases he : u.length = n + 2
  · left
    rw [htake, he, ← words_length n, List.take_length]
  right
  cases u with
  | nil => exact Or.inl rfl
  | cons c u =>
    right
    have hlen : u.length ≤ n := by
      have hh := h.length_le
      rw [words_length, List.length_cons] at hh
      simp at he
      omega
    have hh : u.length ≤ (List.replicate n aLetter).length := by simpa using hlen
    have he' : c :: u = bLetter :: List.take u.length (List.replicate n aLetter) := by
      rw [htake, words, List.cons_append, List.length_cons, List.take_succ_cons, List.take_append_of_le_length hh]
    have ht : u = List.take u.length (List.replicate n aLetter) := (List.cons.inj he').2
    refine ⟨u, congrArg (· :: u) (List.cons.inj he').1, ?_⟩
    intro g hg
    have hr := List.mem_of_mem_take (ht ▸ hg)
    exact congrArg Prod.fst (List.eq_of_mem_replicate hr)

private theorem minimal_endpoint (n : ℕ) (z : G)
    (hz : z ∈ cone gr (root 1) ∩ cone gr (root bit))
    (hw : endpoint n ∈ cone gr z) : z = endpoint n := by
  let w := endpoint n
  change gr.dist 1 z + gr.dist z w = gr.dist 1 w at hw
  have hn : pdist 1 w = gr.dist 1 w := by
    rw [dist_endpoint]; simp [pdist, FreeGroup.norm, w, word_endpoint, words_length]
  have htri : pdist 1 w ≤ pdist 1 z + pdist z w := by
    unfold pdist
    simpa [mul_assoc] using norm_mul_le z.1 (z.1⁻¹ * w.1)
  have hlow := dist_lower 1 z
  have hlow' := dist_lower z w
  have hd : gr.dist 1 z = pdist 1 z := by omega
  have hcat : w.1.toWord = z.1.toWord ++ (z.1⁻¹ * w.1).toWord := by
    have hs := toWord_mul_sublist z.1 (z.1⁻¹ * w.1)
    rw [mul_inv_cancel_left] at hs
    apply hs.eq_of_length_le
    have hp : pdist 1 z + pdist z w = pdist 1 w := by omega
    simpa [pdist, FreeGroup.norm] using hp.le
  have hpre : z.1.toWord <+: words n := by
    rw [← word_endpoint, hcat]
    exact List.prefix_append _ _
  rcases prefix_words hpre with hfull | hempty | ⟨l, hl, ha⟩
  · have hnorm : pdist 1 z = pdist 1 w := by
      simp [pdist, FreeGroup.norm, hfull, w, word_endpoint]
    exact connected.dist_eq_zero_iff.mp (show gr.dist z w = 0 by omega)
  · have hd' : pdist 1 z = 0 := by simp [pdist, FreeGroup.norm, hempty]
    have hc := hz.1
    change gr.dist 1 (root 1) + gr.dist (root 1) z = gr.dist 1 z at hc
    rw [dist_root, hd, hd'] at hc
    omega
  · have hbit (e : C) (he : z ∈ cone gr (root e)) : z.2 = e := by
      have ht := word_tail_from_root e z hl
      have hpd : pdist (root e) z = l.length := by simp [pdist, FreeGroup.norm, ht]
      have hdz : gr.dist 1 z = l.length + 1 := by
        simp [hd, pdist, FreeGroup.norm, hl]
      change gr.dist 1 (root e) + gr.dist (root e) z = gr.dist 1 z at he
      have hd' : gr.dist (root e) z = pdist (root e) z := by
        rw [dist_root, hdz] at he
        omega
      have hg := exact_guard (root e) z hd' (ht.symm ▸ ha)
      change e⁻¹ * z.2 = 1 at hg
      exact (inv_mul_eq_one.mp hg).symm
    exact (bit_ne ((hbit bit hz.2).symm.trans (hbit 1 hz.1))).elim

private theorem endpoint_injective : Function.Injective endpoint := by
  intro a b h
  have hh := congrArg (gr.dist 1) h
  rw [dist_endpoint, dist_endpoint] at hh
  omega

end OMA.X_mo_284442

open OMA.S_mo_284442 OMA.X_mo_284442

theorem OMA.solution : type_of% @OMA.S_mo_284442.main := by
  intro h
  obtain ⟨roots, hr⟩ := h G generators generators_symm generates hyperbolic (root 1) (root bit)
  have hm (n : ℕ) : endpoint n ∈ roots := by
    have hmem : endpoint n ∈ cone gr (root 1) ∩ cone gr (root bit) :=
      ⟨endpoint_in_cone 1 n, endpoint_in_cone bit n⟩
    rw [hr] at hmem
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hzmem, hzw⟩ := Set.mem_iUnion.mp hz
    have hself : z ∈ cone gr z := by
      change gr.dist 1 z + gr.dist z z = gr.dist 1 z
      simp
    have hzcone : z ∈ cone gr (root 1) ∩ cone gr (root bit) := by
      rw [hr]
      exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hzmem, hself⟩⟩
    rwa [minimal_endpoint n z hzcone hzw] at hzmem
  have hf : Finite ℕ := Finite.of_injective
    (fun n => (⟨endpoint n, hm n⟩ : {g // g ∈ roots}))
    (fun a b h => endpoint_injective (congrArg Subtype.val h))
  exact not_finite ℕ
