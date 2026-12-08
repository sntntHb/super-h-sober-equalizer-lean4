/-!
# Disproof of Proposition 4.7 (Property M) and Affirmative Resolution of Question 1.5 (Equalizers of Super H-Sober Spaces)

Standalone pure Lean 4 (`Init`-only) formalization of two results concerning
arXiv:2109.11299 ("On some open problems concerning strong d-spaces and super H-sober spaces"):

1. `prop_4_7_counterexample`: There exists an irreducible subset system (R-subset system)
   `H : RSubsetSystem.{0}` that fails Property M, refuting Proposition 4.7 of arXiv:2109.11299
   and showing that the paper's claimed resolutions of Questions 1.3–1.8 (which rely on
   Proposition 4.7) are invalid.

2. `question_1_5_equalizer_superHSober`: For ANY R-subset system `H : RSubsetSystem.{u}`
   (without assuming Property M), any super H-sober space `X`, any T_0 space `Y`, and any
   continuous maps `f, g : X → Y`, the equalizer subspace `E(f, g) = {x ∈ X | f(x) = g(x)}`
   is super H-sober. This completely resolves Question 1.5 (arXiv:2109.11299, lines 104–105;
   originally posed by X. Xu, Topology Appl. 289 (2021) 107548) in the affirmative.
-/

universe u v

namespace SuperHSober

/-! ## Section 1: Classical Logic and Zorn's Lemma (Init-only) -/

private theorem by_contradiction {p : Prop} (h : ¬ p → False) : p :=
  match Classical.em p with
  | Or.inl hp => hp
  | Or.inr hnp => False.elim (h hnp)

private theorem not_forall_of_exists_not {α : Type u} {p : α → Prop}
    (h : ∃ x, ¬ p x) : ¬ ∀ x, p x :=
  fun hall => let ⟨x, hnx⟩ := h; hnx (hall x)

private theorem exists_not_of_not_forall {α : Type u} {p : α → Prop}
    (h : ¬ ∀ x, p x) : ∃ x, ¬ p x :=
  by_contradiction fun hne => h fun x => by_contradiction fun hnx => hne ⟨x, hnx⟩

private theorem not_exists_iff_forall_not {α : Type u} {p : α → Prop} :
    (¬ ∃ x, p x) ↔ ∀ x, ¬ p x :=
  ⟨fun h x hx => h ⟨x, hx⟩, fun h ⟨x, hx⟩ => h x hx⟩

/-- Zorn's Lemma for a poset `(P, le)` where every nonempty chain has an upper bound
    (and `P` itself is nonempty, so even the empty chain has an upper bound).
    Proved via Lewin's (1991) conforming-set argument using only `Classical.choice`. -/
theorem zorn_poset {P : Type u} (le : P → P → Prop)
    (le_refl : ∀ x, le x x)
    (le_trans : ∀ {x y z}, le x y → le y z → le x z)
    (le_antisymm : ∀ {x y}, le x y → le y x → x = y)
    (hnonempty : Nonempty P)
    (hchain : ∀ C : P → Prop, (∃ x, C x) → (∀ x y, C x → C y → le x y ∨ le y x) →
      ∃ u, ∀ x, C x → le x u) :
    ∃ m : P, ∀ x, le m x → x = m := by
  let lt : P → P → Prop := fun x y => le x y ∧ x ≠ y
  have lt_irrefl : ∀ x, ¬ lt x x := fun x h => h.2 rfl
  have lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z := fun hxy hyz =>
    ⟨le_trans hxy.1 hyz.1, fun h => hxy.2 (le_antisymm hxy.1 (h ▸ hyz.1))⟩
  have lt_asymm : ∀ {x y}, lt x y → ¬ lt y x := fun hxy hyx =>
    lt_irrefl _ (lt_trans hxy hyx)
  apply by_contradiction
  intro hnomax
  have hstrict : ∀ x : P, ∃ y : P, lt x y := by
    intro x
    have : ¬ ∀ y, le x y → y = x := fun h => hnomax ⟨x, h⟩
    let ⟨y, hy⟩ := exists_not_of_not_forall this
    have hle : le x y := by_contradiction fun hn => hy (fun h => False.elim (hn h))
    have hne : x ≠ y := fun h => hy (fun _ => h.symm)
    exact ⟨y, hle, hne⟩
  have hchain_strict : ∀ C : P → Prop, (∀ x y, C x → C y → le x y ∨ le y x) →
      ∃ u : P, ∀ x, C x → lt x u := by
    intro C hC
    match Classical.em (∃ x, C x) with
    | Or.inl hne =>
      let ⟨u, hu⟩ := hchain C hne hC
      let ⟨v, hv⟩ := hstrict u
      exact ⟨v, fun x hx => ⟨le_trans (hu x hx) hv.1, fun h => hv.2 (le_antisymm hv.1 (h ▸ hu x hx))⟩⟩
    | Or.inr hem =>
      let ⟨x0⟩ := hnonempty
      exact ⟨x0, fun x hx => False.elim (hem ⟨x, hx⟩)⟩
  -- Choose a strict upper bound function `g` on all chains
  let IsChain : (P → Prop) → Prop := fun C => ∀ x y, C x → C y → le x y ∨ le y x
  let g : (C : P → Prop) → IsChain C → P := fun C hC =>
    Classical.choose (hchain_strict C hC)
  have hg : ∀ (C : P → Prop) (hC : IsChain C) (x : P), C x → lt x (g C hC) :=
    fun C hC => Classical.choose_spec (hchain_strict C hC)
  have g_ext : ∀ (C1 C2 : P → Prop) (h1 : IsChain C1) (h2 : IsChain C2),
      (∀ x, C1 x ↔ C2 x) → g C1 h1 = g C2 h2 := by
    intro C1 C2 h1 h2 heq
    have hfun : C1 = C2 := funext fun x => propext (heq x)
    subst hfun
    rfl
  -- Initial segment of `A` strictly below `x`
  let seg : (P → Prop) → P → (P → Prop) := fun A x y => A y ∧ lt y x
  -- Well-ordered by `lt`: every nonempty subset has a `lt`-minimum
  let IsWO : (P → Prop) → Prop := fun A =>
    IsChain A ∧ ∀ S : P → Prop, (∀ x, S x → A x) → (∃ x, S x) →
      ∃ m, S m ∧ ∀ y, S y → le m y
  -- Conforming (good) subsets
  let Good : (P → Prop) → Prop := fun A =>
    ∃ hwo : IsWO A, ∀ x, A x →
      x = g (seg A x) (fun a b ha hb => hwo.1 a b ha.1 hb.1)
  -- Helper: any two elements of a chain are equal or strictly ordered
  have chain_trich : ∀ {A : P → Prop}, IsChain A → ∀ {x y}, A x → A y →
      lt x y ∨ x = y ∨ lt y x := by
    intro A hA x y hx hy
    match Classical.em (x = y) with
    | Or.inl h => exact Or.inr (Or.inl h)
    | Or.inr hne =>
      match hA x y hx hy with
      | Or.inl hle => exact Or.inl ⟨hle, hne⟩
      | Or.inr hle => exact Or.inr (Or.inr ⟨hle, fun h => hne h.symm⟩)
  -- Initial segment relation between two sets
  let InitSeg : (P → Prop) → (P → Prop) → Prop := fun A B =>
    (∀ x, A x → B x) ∧ ∀ x y, A y → B x → lt x y → A x
  -- Lemma 1: For any two good sets A, B, either InitSeg A B or InitSeg B A
  have good_comp : ∀ A B, Good A → Good B → InitSeg A B ∨ InitSeg B A := by
    intro A B ⟨hwoA, hgA⟩ ⟨hwoB, hgB⟩
    let I : P → Prop := fun x => A x ∧ B x ∧ ∀ y, seg A x y ↔ seg B x y
    have hI_subA : ∀ x, I x → A x := fun _ h => h.1
    have hI_subB : ∀ x, I x → B x := fun _ h => h.2.1
    have hI_downA : ∀ x y, I y → A x → lt x y → I x := by
      intro x y hIy hAx hxy
      have hBx : B x := ((hIy.2.2 x).mp ⟨hAx, hxy⟩).1
      refine ⟨hAx, hBx, fun z => ?_⟩
      constructor
      · intro ⟨hAz, hzx⟩
        have hzy : lt z y := lt_trans hzx hxy
        exact ⟨((hIy.2.2 z).mp ⟨hAz, hzy⟩).1, hzx⟩
      · intro ⟨hBz, hzx⟩
        have hzy : lt z y := lt_trans hzx hxy
        exact ⟨((hIy.2.2 z).mpr ⟨hBz, hzy⟩).1, hzx⟩
    have hI_downB : ∀ x y, I y → B x → lt x y → I x := by
      intro x y hIy hBx hxy
      have hAx : A x := ((hIy.2.2 x).mpr ⟨hBx, hxy⟩).1
      exact hI_downA x y hIy hAx hxy
    match Classical.em (∀ x, A x → I x), Classical.em (∀ x, B x → I x) with
    | Or.inl hAI, _ =>
      exact Or.inl ⟨fun x hx => (hAI x hx).2.1, fun x y hy hBx hxy =>
        (hI_downB x y (hAI y hy) hBx hxy).1⟩
    | _, Or.inl hBI =>
      exact Or.inr ⟨fun x hx => (hBI x hx).1, fun x y hy hAx hxy =>
        (hI_downA x y (hBI y hy) hAx hxy).2.1⟩
    | Or.inr hnAI, Or.inr hnBI =>
      -- Both A \ I and B \ I are nonempty; take their minima a, b
      let ⟨a0, ha0⟩ := exists_not_of_not_forall hnAI
      have ha0' : A a0 ∧ ¬ I a0 := ⟨by_contradiction fun h => ha0 (fun hA => False.elim (h hA)),
        fun hI => ha0 (fun _ => hI)⟩
      let ⟨a, ⟨hAa, hnIa⟩, hamin⟩ := hwoA.2 (fun x => A x ∧ ¬ I x) (fun _ h => h.1) ⟨a0, ha0'⟩
      let ⟨b0, hb0⟩ := exists_not_of_not_forall hnBI
      have hb0' : B b0 ∧ ¬ I b0 := ⟨by_contradiction fun h => hb0 (fun hB => False.elim (h hB)),
        fun hI => hb0 (fun _ => hI)⟩
      let ⟨b, ⟨hBb, hnIb⟩, hbmin⟩ := hwoB.2 (fun x => B x ∧ ¬ I x) (fun _ h => h.1) ⟨b0, hb0'⟩
      -- Show seg A a = I and seg B b = I
      have hsegA : ∀ y, seg A a y ↔ I y := by
        intro y
        constructor
        · intro ⟨hAy, hya⟩
          exact by_contradiction fun hnIy => lt_asymm hya ⟨hamin y ⟨hAy, hnIy⟩, fun h => hya.2 h.symm⟩
        · intro hIy
          refine ⟨hIy.1, ?_⟩
          match chain_trich hwoA.1 hIy.1 hAa with
          | Or.inl h => exact h
          | Or.inr (Or.inl heq) => exact False.elim (hnIa (heq ▸ hIy))
          | Or.inr (Or.inr hay) => exact False.elim (hnIa (hI_downA a y hIy hAa hay))
      have hsegB : ∀ y, seg B b y ↔ I y := by
        intro y
        constructor
        · intro ⟨hBy, hyb⟩
          exact by_contradiction fun hnIy => lt_asymm hyb ⟨hbmin y ⟨hBy, hnIy⟩, fun h => hyb.2 h.symm⟩
        · intro hIy
          refine ⟨hIy.2.1, ?_⟩
          match chain_trich hwoB.1 hIy.2.1 hBb with
          | Or.inl h => exact h
          | Or.inr (Or.inl heq) => exact False.elim (hnIb (heq ▸ hIy))
          | Or.inr (Or.inr hby) => exact False.elim (hnIb (hI_downB b y hIy hBb hby))
      have hab : a = b :=
        (hgA a hAa).trans <|
          (g_ext _ _ (fun x y hx hy => hwoA.1 x y hx.1 hy.1)
            (fun x y hx hy => hwoB.1 x y hx.1 hy.1)
            fun y => (hsegA y).trans (hsegB y).symm).trans (hgB b hBb).symm
      have hIa : I a := ⟨hAa, hab ▸ hBb, fun y => (hsegA y).trans (hab ▸ (hsegB y).symm)⟩
      exact False.elim (hnIa hIa)
  -- Lemma 2: Union U of all good sets is good
  let U : P → Prop := fun x => ∃ A, Good A ∧ A x
  have hU_init : ∀ A, Good A → InitSeg A U := by
    intro A hGA
    refine ⟨fun x hx => ⟨A, hGA, hx⟩, fun x y hAy ⟨B, hGB, hBx⟩ hxy => ?_⟩
    match good_comp A B hGA hGB with
    | Or.inl ⟨hAB, _⟩ =>
      -- A is init seg of B; if x ∈ B and y ∈ A and x < y then x ∈ A
      match good_comp A B hGA hGB with
      | Or.inl ⟨_, hdown⟩ => exact hdown x y hAy hBx hxy
      | Or.inr ⟨hBA, _⟩ => exact hBA x hBx
    | Or.inr ⟨hBA, _⟩ => exact hBA x hBx
  have hU_chain : IsChain U := by
    intro x y ⟨A, hGA, hAx⟩ ⟨B, hGB, hBy⟩
    match good_comp A B hGA hGB with
    | Or.inl ⟨hAB, _⟩ => exact hGB.1.1 x y (hAB x hAx) hBy
    | Or.inr ⟨hBA, _⟩ => exact hGA.1.1 x y hAx (hBA y hBy)
  have hU_wo : IsWO U := by
    refine ⟨hU_chain, fun S hSU ⟨x0, hx0⟩ => ?_⟩
    let ⟨A, hGA, hAx0⟩ := hSU x0 hx0
    let ⟨m, ⟨hAm, hSm⟩, hmmin⟩ := hGA.1.2 (fun z => A z ∧ S z) (fun _ h => h.1) ⟨x0, hAx0, hx0⟩
    refine ⟨m, hSm, fun y hSy => ?_⟩
    match chain_trich hU_chain (hSU m hSm) (hSU y hSy) with
    | Or.inl hmy => exact hmy.1
    | Or.inr (Or.inl heq) => exact heq ▸ le_refl m
    | Or.inr (Or.inr hym) =>
      have hAy : A y := (hU_init A hGA).2 y m hAm (hSU y hSy) hym
      exact hmmin y ⟨hAy, hSy⟩
  have hU_good : Good U := by
    refine ⟨hU_wo, fun x ⟨A, hGA, hAx⟩ => ?_⟩
    have hseg : ∀ y, seg U x y ↔ seg A x y := by
      intro y
      constructor
      · intro ⟨hUy, hyx⟩
        exact ⟨(hU_init A hGA).2 y x hAx hUy hyx, hyx⟩
      · intro ⟨hAy, hyx⟩
        exact ⟨⟨A, hGA, hAy⟩, hyx⟩
    exact (hGA.2 x hAx).trans
      (g_ext _ _ (fun a b ha hb => hGA.1.1 a b ha.1 hb.1)
        (fun a b ha hb => hU_wo.1 a b ha.1 hb.1) fun y => (hseg y).symm)
  -- Extend U by u = g U hU_chain
  let u : P := g U hU_chain
  have hu_gt : ∀ x, U x → lt x u := hg U hU_chain
  let U' : P → Prop := fun x => U x ∨ x = u
  have hU'_chain : IsChain U' := by
    intro x y hx hy
    match hx, hy with
    | Or.inl hUx, Or.inl hUy => exact hU_chain x y hUx hUy
    | Or.inl hUx, Or.inr heq => exact Or.inl (heq ▸ (hu_gt x hUx).1)
    | Or.inr heq, Or.inl hUy => exact Or.inr (heq ▸ (hu_gt y hUy).1)
    | Or.inr heq1, Or.inr heq2 => exact Or.inl (heq1 ▸ heq2 ▸ le_refl u)
  have hU'_wo : IsWO U' := by
    refine ⟨hU'_chain, fun S hSU' ⟨x0, hx0⟩ => ?_⟩
    match Classical.em (∃ y, U y ∧ S y) with
    | Or.inl ⟨y0, hy0U, hy0S⟩ =>
      let ⟨m, ⟨hUm, hSm⟩, hmmin⟩ := hU_wo.2 (fun z => U z ∧ S z) (fun _ h => h.1) ⟨y0, hy0U, hy0S⟩
      refine ⟨m, hSm, fun z hSz => ?_⟩
      match hSU' z hSz with
      | Or.inl hUz => exact hmmin z ⟨hUz, hSz⟩
      | Or.inr heq => exact heq ▸ (hu_gt m hUm).1
    | Or.inr hnoU =>
      have hSu : S u := by
        match hSU' x0 hx0 with
        | Or.inl hUx0 => exact False.elim (hnoU ⟨x0, hUx0, hx0⟩)
        | Or.inr heq => exact heq ▸ hx0
      refine ⟨u, hSu, fun z hSz => ?_⟩
      match hSU' z hSz with
      | Or.inl hUz => exact False.elim (hnoU ⟨z, hUz, hSz⟩)
      | Or.inr heq => exact heq ▸ le_refl u
  have hU'_good : Good U' := by
    refine ⟨hU'_wo, fun x hx => ?_⟩
    match hx with
    | Or.inl hUx =>
      have hseg : ∀ y, seg U' x y ↔ seg U x y := by
        intro y
        constructor
        · intro ⟨hU'y, hyx⟩
          match hU'y with
          | Or.inl hUy => exact ⟨hUy, hyx⟩
          | Or.inr heq => exact False.elim (lt_asymm (hu_gt x hUx) (heq ▸ hyx))
        · intro ⟨hUy, hyx⟩
          exact ⟨Or.inl hUy, hyx⟩
      exact (hU_good.2 x hUx).trans
        (g_ext _ _ (fun a b ha hb => hU_wo.1 a b ha.1 hb.1)
          (fun a b ha hb => hU'_wo.1 a b ha.1 hb.1) fun y => (hseg y).symm)
    | Or.inr heq =>
      subst heq
      have hseg : ∀ y, seg U' u y ↔ U y := by
        intro y
        constructor
        · intro ⟨hU'y, hyu⟩
          match hU'y with
          | Or.inl hUy => exact hUy
          | Or.inr heq => exact False.elim (lt_irrefl u (heq ▸ hyu))
        · intro hUy
          exact ⟨Or.inl hUy, hu_gt y hUy⟩
      exact g_ext U (seg U' u) hU_chain (fun a b ha hb => hU'_wo.1 a b ha.1 hb.1)
        (fun y => (hseg y).symm)
  have huU : U u := ⟨U', hU'_good, Or.inr rfl⟩
  exact lt_irrefl u (hu_gt u huU)

/-! ## Section 2: T_0 Topological Spaces and Basic Definitions -/

/-- A `T_0` topological space in universe `u`. -/
structure Top0Space : Type (u + 1) where
  Carrier : Type u
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ ℱ : (Carrier → Prop) → Prop,
    (∀ U, ℱ U → IsOpen U) → IsOpen (fun x => ∃ U, ℱ U ∧ U x)
  t0 : ∀ x y : Carrier, (∀ U, IsOpen U → (U x ↔ U y)) → x = y

namespace Top0Space

variable (X Y Z : Top0Space.{u})

theorem isOpen_empty : X.IsOpen (fun _ => False) := by
  have h := X.isOpen_sUnion (fun _ => False) (fun _ h => False.elim h)
  have heq : (fun x : X.Carrier => ∃ (U : X.Carrier → Prop), False ∧ U x) = (fun _ => False) :=
    funext fun _ => propext ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
  exact heq ▸ h

theorem isOpen_union {U V : X.Carrier → Prop} (hU : X.IsOpen U) (hV : X.IsOpen V) :
    X.IsOpen (fun x => U x ∨ V x) := by
  let ℱ : (X.Carrier → Prop) → Prop := fun W => W = U ∨ W = V
  have h := X.isOpen_sUnion ℱ fun W hW => match hW with
    | Or.inl hWU => hWU ▸ hU
    | Or.inr hWV => hWV ▸ hV
  have heq : (fun x => ∃ W, ℱ W ∧ W x) = (fun x => U x ∨ V x) :=
    funext fun x => propext
      ⟨fun ⟨_, hW, hWx⟩ => match hW with | Or.inl hWU => Or.inl (hWU ▸ hWx) | Or.inr hWV => Or.inr (hWV ▸ hWx),
       fun h => match h with | Or.inl hx => ⟨U, Or.inl rfl, hx⟩ | Or.inr hx => ⟨V, Or.inr rfl, hx⟩⟩
  exact heq ▸ h

def IsClosed (F : X.Carrier → Prop) : Prop :=
  X.IsOpen (fun x => ¬ F x)

theorem isClosed_univ : X.IsClosed (fun _ => True) := by
  unfold IsClosed
  have heq : (fun _ : X.Carrier => ¬ True) = (fun _ => False) :=
    funext fun _ => propext ⟨fun h => h trivial, False.elim⟩
  exact heq ▸ X.isOpen_empty

theorem isClosed_empty : X.IsClosed (fun _ => False) := by
  unfold IsClosed
  have heq : (fun _ : X.Carrier => ¬ False) = (fun _ => True) :=
    funext fun _ => propext ⟨fun _ => trivial, fun _ h => h⟩
  exact heq ▸ X.isOpen_univ

theorem isClosed_inter {F G : X.Carrier → Prop} (hF : X.IsClosed F) (hG : X.IsClosed G) :
    X.IsClosed (fun x => F x ∧ G x) := by
  unfold IsClosed
  have h := X.isOpen_union hF hG
  have heq : (fun x => ¬ F x ∨ ¬ G x) = (fun x => ¬ (F x ∧ G x)) :=
    funext fun x => propext
      ⟨fun h ⟨hFx, hGx⟩ => match h with | Or.inl hn => hn hFx | Or.inr hn => hn hGx,
       fun h => match Classical.em (F x) with
         | Or.inl hFx => Or.inr fun hGx => h ⟨hFx, hGx⟩
         | Or.inr hnFx => Or.inl hnFx⟩
  exact heq ▸ h

theorem isClosed_sInter (𝒞 : (X.Carrier → Prop) → Prop)
    (h𝒞 : ∀ F, 𝒞 F → X.IsClosed F) :
    X.IsClosed (fun x => ∀ F, 𝒞 F → F x) := by
  unfold IsClosed
  let ℱ : (X.Carrier → Prop) → Prop := fun U => ∃ F, 𝒞 F ∧ U = (fun x => ¬ F x)
  have h := X.isOpen_sUnion ℱ fun U ⟨F, hF, hU⟩ => hU ▸ h𝒞 F hF
  have heq : (fun x => ∃ U, ℱ U ∧ U x) = (fun x => ¬ ∀ F, 𝒞 F → F x) :=
    funext fun x => propext
      ⟨fun ⟨U, ⟨F, hF, hU⟩, hUx⟩ hall => (hU ▸ hUx) (hall F hF),
       fun h =>
         let ⟨F, hF⟩ := exists_not_of_not_forall h
         have hCF : 𝒞 F := by_contradiction fun hn => hF (fun hc => False.elim (hn hc))
         have hnFx : ¬ F x := fun hFx => hF (fun _ => hFx)
         ⟨fun y => ¬ F y, ⟨F, hCF, rfl⟩, hnFx⟩⟩
  exact heq ▸ h

theorem isOpen_compl_of_isClosed {F : X.Carrier → Prop} (hF : X.IsClosed F) :
    X.IsOpen (fun x => ¬ F x) := hF

theorem isClosed_compl_of_isOpen {U : X.Carrier → Prop} (hU : X.IsOpen U) :
    X.IsClosed (fun x => ¬ U x) := by
  unfold IsClosed
  have heq : U = (fun x => ¬ ¬ U x) :=
    funext fun x => propext ⟨fun h hn => hn h, fun h => by_contradiction fun hn => h hn⟩
  exact heq ▸ hU

/-- Closure of a subset `A` in `X`. -/
def closure (A : X.Carrier → Prop) : X.Carrier → Prop :=
  fun x => ∀ U, X.IsOpen U → U x → ∃ a, A a ∧ U a

theorem subset_closure (A : X.Carrier → Prop) {x : X.Carrier} (hx : A x) :
    X.closure A x :=
  fun _ _ hUx => ⟨x, hx, hUx⟩

theorem isClosed_closure (A : X.Carrier → Prop) : X.IsClosed (X.closure A) := by
  unfold IsClosed
  let ℱ : (X.Carrier → Prop) → Prop := fun U => X.IsOpen U ∧ ∀ a, A a → ¬ U a
  have h := X.isOpen_sUnion ℱ (fun _ hU => hU.1)
  have heq : (fun x => ∃ U, ℱ U ∧ U x) = (fun x => ¬ X.closure A x) :=
    funext fun x => propext
      ⟨fun ⟨U, ⟨hU, hdisj⟩, hUx⟩ hcl =>
         let ⟨a, hAa, hUa⟩ := hcl U hU hUx
         hdisj a hAa hUa,
       fun hncl => by
         unfold closure at hncl
         let ⟨U, hU⟩ := exists_not_of_not_forall hncl
         have hopen : X.IsOpen U := by_contradiction fun hn => hU (fun ho => False.elim (hn ho))
         have hUx : U x := by_contradiction fun hn => hU (fun _ h => False.elim (hn h))
         have hdisj : ∀ a, A a → ¬ U a := fun a hAa hUa => hU (fun _ _ => ⟨a, hAa, hUa⟩)
         exact ⟨U, ⟨hopen, hdisj⟩, hUx⟩⟩
  exact heq ▸ h

theorem closure_minimal {A F : X.Carrier → Prop} (hF : X.IsClosed F)
    (hAF : ∀ a, A a → F a) : ∀ x, X.closure A x → F x := by
  intro x hx
  exact by_contradiction fun hnFx =>
    let ⟨a, hAa, hnFa⟩ := hx (fun y => ¬ F y) hF hnFx
    hnFa (hAF a hAa)

/-- Specialization order: `x ≤ y` iff `x ∈ cl({y})`, equivalently every open set
    containing `x` also contains `y`. -/
def specLe (x y : X.Carrier) : Prop :=
  X.closure (fun z => z = y) x

theorem specLe_iff_open {x y : X.Carrier} :
    X.specLe x y ↔ ∀ U, X.IsOpen U → U x → U y := by
  constructor
  · intro h U hU hUx
    let ⟨z, hz, hUz⟩ := h U hU hUx
    exact hz ▸ hUz
  · intro h U hU hUx
    exact ⟨y, rfl, h U hU hUx⟩

theorem specLe_refl (x : X.Carrier) : X.specLe x x :=
  X.specLe_iff_open.mpr fun _ _ h => h

theorem specLe_trans {x y z : X.Carrier} (hxy : X.specLe x y) (hyz : X.specLe y z) :
    X.specLe x z :=
  X.specLe_iff_open.mpr fun U hU hUx =>
    X.specLe_iff_open.mp hyz U hU (X.specLe_iff_open.mp hxy U hU hUx)

theorem specLe_antisymm {x y : X.Carrier} (hxy : X.specLe x y) (hyx : X.specLe y x) :
    x = y :=
  X.t0 x y fun U hU => ⟨X.specLe_iff_open.mp hxy U hU, X.specLe_iff_open.mp hyx U hU⟩

/-- A subset `B` is saturated iff it is an upper set in the specialization order. -/
def IsSaturated (B : X.Carrier → Prop) : Prop :=
  ∀ x y, B x → X.specLe x y → B y

/-- Upward closure in the specialization order. -/
def upSet (A : X.Carrier → Prop) : X.Carrier → Prop :=
  fun y => ∃ x, A x ∧ X.specLe x y

theorem isSaturated_upSet (A : X.Carrier → Prop) : X.IsSaturated (X.upSet A) :=
  fun _ _ ⟨a, hAa, hax⟩ hxy => ⟨a, hAa, X.specLe_trans hax hxy⟩

theorem subset_upSet (A : X.Carrier → Prop) {x : X.Carrier} (hx : A x) : X.upSet A x :=
  ⟨x, hx, X.specLe_refl x⟩

/-- Compactness of a subset `K ⊆ X`. -/
def IsCompact (K : X.Carrier → Prop) : Prop :=
  ∀ ℱ : (X.Carrier → Prop) → Prop,
    (∀ U, ℱ U → X.IsOpen U) →
    (∀ x, K x → ∃ U, ℱ U ∧ U x) →
    ∃ L : List (X.Carrier → Prop),
      (∀ U, U ∈ L → ℱ U) ∧ ∀ x, K x → ∃ U, U ∈ L ∧ U x

/-- Irreducibility of a subset `A ⊆ X`. -/
def IsIrreducible (A : X.Carrier → Prop) : Prop :=
  (∃ a, A a) ∧
  ∀ B C : X.Carrier → Prop, X.IsClosed B → X.IsClosed C →
    (∀ a, A a → B a ∨ C a) →
    (∀ a, A a → B a) ∨ (∀ a, A a → C a)

theorem isIrreducible_singleton (x : X.Carrier) : X.IsIrreducible (fun y => y = x) := by
  refine ⟨⟨x, rfl⟩, fun B C _ _ hBC => ?_⟩
  match hBC x rfl with
  | Or.inl hB => exact Or.inl fun y hy => hy ▸ hB
  | Or.inr hC => exact Or.inr fun y hy => hy ▸ hC

/-- Continuity of `f : X → Y`. -/
def Continuous (X Y : Top0Space.{u}) (f : X.Carrier → Y.Carrier) : Prop :=
  ∀ U : Y.Carrier → Prop, Y.IsOpen U → X.IsOpen (fun x => U (f x))

/-- Direct image of a subset under `f`. -/
def image {α β : Type u} (f : α → β) (A : α → Prop) : β → Prop :=
  fun y => ∃ x, A x ∧ f x = y

theorem continuous_id (X : Top0Space.{u}) : Continuous X X (fun x => x) :=
  fun _ hU => hU

theorem continuous_comp {X Y Z : Top0Space.{u}} {f : X.Carrier → Y.Carrier}
    {g : Y.Carrier → Z.Carrier} (hf : Continuous X Y f) (hg : Continuous Y Z g) :
    Continuous X Z (fun x => g (f x)) :=
  fun U hU => hf (fun y => U (g y)) (hg U hU)

theorem continuous_monotone {X Y : Top0Space.{u}} {f : X.Carrier → Y.Carrier}
    (hf : Continuous X Y f) {x y : X.Carrier} (hxy : X.specLe x y) :
    Y.specLe (f x) (f y) :=
  Y.specLe_iff_open.mpr fun U hU hUfx =>
    X.specLe_iff_open.mp hxy (fun z => U (f z)) (hf U hU) hUfx

theorem continuous_image_irreducible {X Y : Top0Space.{u}} {f : X.Carrier → Y.Carrier}
    (hf : Continuous X Y f) {A : X.Carrier → Prop} (hA : X.IsIrreducible A) :
    Y.IsIrreducible (image f A) := by
  refine ⟨let ⟨a, ha⟩ := hA.1; ⟨f a, a, ha, rfl⟩, fun B C hB hC hBC => ?_⟩
  have hB' : X.IsClosed (fun x => B (f x)) := hf (fun y => ¬ B y) hB
  have hC' : X.IsClosed (fun x => C (f x)) := hf (fun y => ¬ C y) hC
  have hBC' : ∀ a, A a → B (f a) ∨ C (f a) := fun a ha => hBC (f a) ⟨a, ha, rfl⟩
  match hA.2 _ _ hB' hC' hBC' with
  | Or.inl h => exact Or.inl fun y ⟨a, ha, hfa⟩ => hfa ▸ h a ha
  | Or.inr h => exact Or.inr fun y ⟨a, ha, hfa⟩ => hfa ▸ h a ha

theorem continuous_image_compact {X Y : Top0Space.{u}} {f : X.Carrier → Y.Carrier}
    (hf : Continuous X Y f) {K : X.Carrier → Prop} (hK : X.IsCompact K) :
    Y.IsCompact (image f K) := by
  intro ℱ hℱ hcov
  let 𝒢 : (X.Carrier → Prop) → Prop := fun V => ∃ U, ℱ U ∧ V = (fun x => U (f x))
  have h𝒢 : ∀ V, 𝒢 V → X.IsOpen V := fun V ⟨U, hU, hV⟩ => hV ▸ hf U (hℱ U hU)
  have hcov' : ∀ x, K x → ∃ V, 𝒢 V ∧ V x := fun x hx =>
    let ⟨U, hU, hUfx⟩ := hcov (f x) ⟨x, hx, rfl⟩
    ⟨fun z => U (f z), ⟨U, hU, rfl⟩, hUfx⟩
  let ⟨L, hL𝒢, hLcov⟩ := hK 𝒢 h𝒢 hcov'
  have hlift : ∀ L0 : List (X.Carrier → Prop), (∀ V, V ∈ L0 → 𝒢 V) →
      ∃ L' : List (Y.Carrier → Prop), (∀ U, U ∈ L' → ℱ U) ∧
        ∀ x, (∃ V, V ∈ L0 ∧ V x) → ∃ U, U ∈ L' ∧ U (f x) := by
    intro L0
    induction L0 with
    | nil =>
      intro _
      exact ⟨[], (fun _ h => nomatch h), (fun _ ⟨_, h, _⟩ => nomatch h)⟩
    | cons V Vs ih =>
      intro hmem
      let ⟨U0, hU0ℱ, hVU0⟩ := hmem V (List.Mem.head _)
      let ⟨L', hL'ℱ, hL'cov⟩ := ih fun W hW => hmem W (List.Mem.tail _ hW)
      refine ⟨U0 :: L', ?_, ?_⟩
      · intro U hU
        cases hU with
        | head => exact hU0ℱ
        | tail _ hm => exact hL'ℱ U hm
      · intro x ⟨W, hW, hWx⟩
        cases hW with
        | head =>
          exact ⟨U0, List.Mem.head _, (congrFun hVU0 x) ▸ hWx⟩
        | tail _ hm =>
          let ⟨U, hUL', hUfx⟩ := hL'cov x ⟨W, hm, hWx⟩
          exact ⟨U, List.Mem.tail _ hUL', hUfx⟩
  let ⟨L', hL'ℱ, hL'cov⟩ := hlift L hL𝒢
  exact ⟨L', hL'ℱ, fun y ⟨x, hx, hfx⟩ => hfx ▸ hL'cov x (hLcov x hx)⟩

end Top0Space

/-! ## Section 3: Smyth Power Space `P_S(X)` -/

/-- Elements of `K(X)`: nonempty compact saturated subsets of `X`. -/
structure CompactSat (X : Top0Space.{u}) : Type u where
  mem : X.Carrier → Prop
  nonempty : ∃ x, mem x
  compact : X.IsCompact mem
  saturated : X.IsSaturated mem

theorem CompactSat.ext {X : Top0Space.{u}} {K1 K2 : CompactSat X}
    (h : ∀ x, K1.mem x ↔ K2.mem x) : K1 = K2 := by
  cases K1; cases K2
  have hfun : _ = _ := funext fun x => propext (h x)
  subst hfun
  rfl

/-- Basic open set `□ U = {K ∈ K(X) | K ⊆ U}` in `P_S(X)`. -/
def Box {X : Top0Space.{u}} (U : X.Carrier → Prop) : CompactSat X → Prop :=
  fun K => ∀ x, K.mem x → U x

/-- The Smyth power space `P_S(X)` with the upper Vietoris topology. -/
def SmythSpace (X : Top0Space.{u}) : Top0Space.{u} where
  Carrier := CompactSat X
  IsOpen W := ∀ K, W K → ∃ U, X.IsOpen U ∧ Box U K ∧ ∀ K', Box U K' → W K'
  isOpen_univ := fun K _ => ⟨fun _ => True, X.isOpen_univ, fun _ _ => trivial, fun _ _ => trivial⟩
  isOpen_inter := fun W1 W2 hW1 hW2 K ⟨h1, h2⟩ =>
    let ⟨U1, hU1, hK1, hsub1⟩ := hW1 K h1
    let ⟨U2, hU2, hK2, hsub2⟩ := hW2 K h2
    ⟨fun x => U1 x ∧ U2 x, X.isOpen_inter U1 U2 hU1 hU2,
     fun x hx => ⟨hK1 x hx, hK2 x hx⟩,
     fun K' hK' => ⟨hsub1 K' fun x hx => (hK' x hx).1, hsub2 K' fun x hx => (hK' x hx).2⟩⟩
  isOpen_sUnion := fun ℱ hℱ K ⟨W, hWF, hWK⟩ =>
    let ⟨U, hU, hKU, hsub⟩ := hℱ W hWF K hWK
    ⟨U, hU, hKU, fun K' hK' => ⟨W, hWF, hsub K' hK'⟩⟩
  t0 := fun K1 K2 h => by
    apply CompactSat.ext
    intro x
    constructor
    · intro hx1
      exact by_contradiction fun hnx2 => by
        let U : X.Carrier → Prop := fun y => ¬ X.specLe y x
        have hUopen : X.IsOpen U := X.isClosed_closure (fun z => z = x)
        have hBoxOpen : ∀ K, Box U K → ∃ V, X.IsOpen V ∧ Box V K ∧ ∀ K', Box V K' → Box U K' :=
          fun K hK => ⟨U, hUopen, hK, fun _ h' => h'⟩
        have hK2U : Box U K2 := fun y hy2 hle => hnx2 (K2.saturated y x hy2 hle)
        have hK1U : Box U K1 := (h (Box U) hBoxOpen).mpr hK2U
        exact hK1U x hx1 (X.specLe_refl x)
    · intro hx2
      exact by_contradiction fun hnx1 => by
        let U : X.Carrier → Prop := fun y => ¬ X.specLe y x
        have hUopen : X.IsOpen U := X.isClosed_closure (fun z => z = x)
        have hBoxOpen : ∀ K, Box U K → ∃ V, X.IsOpen V ∧ Box V K ∧ ∀ K', Box V K' → Box U K' :=
          fun K hK => ⟨U, hUopen, hK, fun _ h' => h'⟩
        have hK1U : Box U K1 := fun y hy1 hle => hnx1 (K1.saturated y x hy1 hle)
        have hK2U : Box U K2 := (h (Box U) hBoxOpen).mp hK1U
        exact hK2U x hx2 (X.specLe_refl x)

theorem smyth_isOpen_Box {X : Top0Space.{u}} {U : X.Carrier → Prop} (hU : X.IsOpen U) :
    (SmythSpace X).IsOpen (Box U) :=
  fun _ hK => ⟨U, hU, hK, fun _ h' => h'⟩

/-- Specialization order on `P_S(X)` is reverse inclusion: `K1 ≤ K2 ↔ K2 ⊆ K1`. -/
theorem smyth_specLe_iff {X : Top0Space.{u}} {K1 K2 : CompactSat X} :
    (SmythSpace X).specLe K1 K2 ↔ ∀ x, K2.mem x → K1.mem x := by
  constructor
  · intro hle x hx2
    exact by_contradiction fun hnx1 => by
      let U : X.Carrier → Prop := fun y => ¬ X.specLe y x
      have hUopen : X.IsOpen U := X.isClosed_closure (fun z => z = x)
      have hK1U : Box U K1 := fun y hy1 hyx => hnx1 (K1.saturated y x hy1 hyx)
      have hK2U : Box U K2 :=
        (SmythSpace X).specLe_iff_open.mp hle (Box U) (smyth_isOpen_Box hUopen) hK1U
      exact hK2U x hx2 (X.specLe_refl x)
  · intro hsub
    refine (SmythSpace X).specLe_iff_open.mpr fun W hW hWK1 => ?_
    let ⟨U, _, hK1U, hsubW⟩ := hW K1 hWK1
    exact hsubW K2 fun x hx2 => hK1U x (hsub x hx2)

/-- Upward closure of a compact set is compact. -/
theorem isCompact_upSet {X : Top0Space.{u}} {A : X.Carrier → Prop} (hA : X.IsCompact A) :
    X.IsCompact (X.upSet A) := by
  intro ℱ hℱ hcov
  have hcovA : ∀ x, A x → ∃ U, ℱ U ∧ U x := fun x hx => hcov x (X.subset_upSet A hx)
  let ⟨L, hLℱ, hLcov⟩ := hA ℱ hℱ hcovA
  refine ⟨L, hLℱ, fun y ⟨x, hx, hxy⟩ => ?_⟩
  let ⟨U, hUL, hUx⟩ := hLcov x hx
  exact ⟨U, hUL, X.specLe_iff_open.mp hxy U (hℱ U (hLℱ U hUL)) hUx⟩

/-- Functorial action `P_S(f) : P_S(X) → P_S(Y)` sending `K ↦ ↑_Y f(K)`. -/
def smythMap {X Y : Top0Space.{u}} (f : X.Carrier → Y.Carrier) (hf : Top0Space.Continuous X Y f)
    (K : CompactSat X) : CompactSat Y where
  mem := Y.upSet (Top0Space.image f K.mem)
  nonempty := let ⟨x, hx⟩ := K.nonempty; ⟨f x, Y.subset_upSet _ ⟨x, hx, rfl⟩⟩
  compact := isCompact_upSet (Top0Space.continuous_image_compact hf K.compact)
  saturated := Y.isSaturated_upSet _

theorem continuous_smythMap {X Y : Top0Space.{u}} {f : X.Carrier → Y.Carrier}
    (hf : Top0Space.Continuous X Y f) :
    Top0Space.Continuous (SmythSpace X) (SmythSpace Y) (smythMap f hf) := by
  intro W hW K hWK
  let ⟨U, hU, hKU, hsubW⟩ := hW (smythMap f hf K) hWK
  refine ⟨fun x => U (f x), hf U hU, ?_, ?_⟩
  · intro x hx
    exact hKU (f x) (Y.subset_upSet _ ⟨x, hx, rfl⟩)
  · intro K' hK'
    apply hsubW
    intro y ⟨z, ⟨x, hx, hfx⟩, hzy⟩
    have hUz : U z := hfx ▸ hK' x hx
    exact Y.specLe_iff_open.mp hzy U hU hUz

/-! ## Section 4: R-Subset Systems, H-Sobriety, Super H-Sobriety, and Property M -/

/-- An irreducible subset system (R-subset system) `H : Top_0 → Set` (arXiv:2109.11299, Def. 4.1–4.2). -/
structure RSubsetSystem : Type (u + 1) where
  H : (X : Top0Space.{u}) → ((X.Carrier → Prop) → Prop)
  singletons : ∀ (X : Top0Space.{u}) (x : X.Carrier), H X (fun y => y = x)
  irred : ∀ (X : Top0Space.{u}) (A : X.Carrier → Prop), H X A → X.IsIrreducible A
  map_mem : ∀ {X Y : Top0Space.{u}} (f : X.Carrier → Y.Carrier),
    Top0Space.Continuous X Y f → ∀ A, H X A → H Y (Top0Space.image f A)

/-- `X` is `H`-sober (arXiv:2109.11299, Def. 4.3). -/
def IsHSober (H : RSubsetSystem.{u}) (X : Top0Space.{u}) : Prop :=
  ∀ A : X.Carrier → Prop, H.H X A →
    ∃ x : X.Carrier, ∀ y : X.Carrier, X.closure A y ↔ X.closure (fun z => z = x) y

/-- `X` is super `H`-sober iff `P_S(X)` is `H`-sober (arXiv:2109.11299, Def. 4.8). -/
def IsSuperHSober (H : RSubsetSystem.{u}) (X : Top0Space.{u}) : Prop :=
  IsHSober H (SmythSpace X)

/-- Property `M` for an R-subset system `H` (arXiv:2109.11299, Section 4, lines 602–604):
    for any `T_0` space `X`, `𝒦 ∈ H(P_S(X))`, and closed `A ∈ M(𝒦)`,
    `{↑(K ∩ A) | K ∈ 𝒦} ∈ H(P_S(X))`. -/
def HasPropertyM (H : RSubsetSystem.{u}) : Prop :=
  ∀ (X : Top0Space.{u}) (𝒦 : CompactSat X → Prop) (A : X.Carrier → Prop),
    H.H (SmythSpace X) 𝒦 →
    X.IsClosed A →
    (∀ K, 𝒦 K → ∃ x, K.mem x ∧ A x) →
    H.H (SmythSpace X) (fun L =>
      ∃ K, 𝒦 K ∧ ∀ x, L.mem x ↔ X.upSet (fun y => K.mem y ∧ A y) x)

/-! ## Section 5: Counterexample Refuting Proposition 4.7 (Property M) -/

section CounterexampleProp47

/-- Carrier `ℕ ⊔ {b}` encoded as `Option Nat` (`none` = `b`, `some n` = `n ∈ ℕ`). -/
private def CofinPlusOpen (U : Option Nat → Prop) : Prop :=
  (∀ n : Nat, ¬ U (some n)) ∨ ∃ N : Nat, ∀ n : Nat, N ≤ n → U (some n)

private def CofinPlusSpace : Top0Space.{0} where
  Carrier := Option Nat
  IsOpen := CofinPlusOpen
  isOpen_univ := Or.inr ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun U V hU hV => by
    match hU, hV with
    | Or.inl hU0, _ => exact Or.inl fun n h => hU0 n h.1
    | _, Or.inl hV0 => exact Or.inl fun n h => hV0 n h.2
    | Or.inr ⟨N1, h1⟩, Or.inr ⟨N2, h2⟩ =>
      exact Or.inr ⟨Nat.max N1 N2, fun n hn =>
        ⟨h1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn),
         h2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)⟩⟩
  isOpen_sUnion := fun ℱ hℱ => by
    match Classical.em (∃ U, ℱ U ∧ ∃ n, U (some n)) with
    | Or.inl ⟨U, hUF, n0, hn0⟩ =>
      match hℱ U hUF with
      | Or.inl hall => exact False.elim (hall n0 hn0)
      | Or.inr ⟨N, hN⟩ => exact Or.inr ⟨N, fun n hn => ⟨U, hUF, hN n hn⟩⟩
    | Or.inr hnone =>
      exact Or.inl fun n ⟨U, hUF, hUn⟩ => hnone ⟨U, hUF, n, hUn⟩
  t0 := fun x y h => by
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some n =>
        have hopen : CofinPlusOpen (fun z => z = none) := Or.inl fun _ hm => nomatch hm
        have hnone : some n = none := (h _ hopen).mp rfl
        exact nomatch hnone
    | some m =>
      cases y with
      | none =>
        have hopen : CofinPlusOpen (fun z => z = none) := Or.inl fun _ hm => nomatch hm
        have hnone : some m = none := (h _ hopen).mpr rfl
        exact nomatch hnone
      | some n =>
        apply by_contradiction
        intro hne
        have hne' : m ≠ n := fun heq => hne (congrArg some heq)
        let U : Option Nat → Prop := fun z => z ≠ some n
        have hU : CofinPlusOpen U := Or.inr ⟨n + 1, fun k hk heq => by
          have : k = n := Option.some.inj heq
          omega⟩
        have hUm : U (some m) := fun heq => hne' (Option.some.inj heq)
        exact ((h U hU).mp hUm) rfl

/-- `CofinPlusSpace` is `T_1`, so its specialization order is equality. -/
private theorem cofinPlus_specLe_eq {x y : Option Nat} :
    CofinPlusSpace.specLe x y ↔ x = y := by
  constructor
  · intro h
    cases x with
    | none =>
      have hopen : CofinPlusSpace.IsOpen (fun z => z = none) := Or.inl fun _ hm => nomatch hm
      exact ((CofinPlusSpace.specLe_iff_open.mp h (fun z => z = none) hopen) rfl).symm
    | some m =>
      cases y with
      | none =>
        have hopen : CofinPlusSpace.IsOpen (fun z => z ≠ none) := Or.inr ⟨0, fun _ _ h => nomatch h⟩
        have hneq : (none : Option Nat) ≠ none :=
          CofinPlusSpace.specLe_iff_open.mp h (fun z => z ≠ none) hopen (fun h => nomatch h)
        exact False.elim (hneq rfl)
      | some n =>
        apply by_contradiction
        intro hne
        have hne' : m ≠ n := fun heq => hne (congrArg some heq)
        let U : Option Nat → Prop := fun z => z ≠ some n
        have hU : CofinPlusOpen U := Or.inr ⟨n + 1, fun k hk heq => by
          have : k = n := Option.some.inj heq
          omega⟩
        exact (CofinPlusSpace.specLe_iff_open.mp h U hU (fun heq => hne' (Option.some.inj heq))) rfl
  · intro h
    exact h ▸ CofinPlusSpace.specLe_refl x

/-- Helper: finite list covering `{some k | k < N} ∩ K`. -/
private theorem cover_below (K : Option Nat → Prop)
    (ℱ : (Option Nat → Prop) → Prop)
    (hcov : ∀ x, K x → ∃ U, ℱ U ∧ U x) :
    ∀ N : Nat, ∃ L : List (Option Nat → Prop),
      (∀ U, U ∈ L → ℱ U) ∧ ∀ n, n < N → K (some n) → ∃ U, U ∈ L ∧ U (some n) := by
  intro N
  induction N with
  | zero => exact ⟨[], (fun _ h => nomatch h), (fun _ h => by omega)⟩
  | succ k ih =>
    let ⟨L, hLℱ, hLcov⟩ := ih
    match Classical.em (K (some k)) with
    | Or.inl hKk =>
      let ⟨U0, hU0ℱ, hU0k⟩ := hcov (some k) hKk
      refine ⟨U0 :: L, ?_, ?_⟩
      · intro U hU
        cases hU with
        | head => exact hU0ℱ
        | tail _ hmem => exact hLℱ U hmem
      · intro n hn hKn
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with
        | Or.inl hlt =>
          let ⟨U, hUL, hUn⟩ := hLcov n hlt hKn
          exact ⟨U, List.Mem.tail _ hUL, hUn⟩
        | Or.inr heq =>
          exact ⟨U0, List.Mem.head _, heq ▸ hU0k⟩
    | Or.inr hnKk =>
      refine ⟨L, hLℱ, fun n hn hKn => ?_⟩
      match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with
      | Or.inl hlt => exact hLcov n hlt hKn
      | Or.inr heq => exact False.elim (hnKk (heq ▸ hKn))

/-- Every subset of `CofinPlusSpace` is compact. -/
private theorem cofinPlus_isCompact (K : Option Nat → Prop) : CofinPlusSpace.IsCompact K := by
  intro ℱ hℱ hcov
  have hnone : ∃ L0 : List (Option Nat → Prop),
      (∀ U, U ∈ L0 → ℱ U) ∧ (K none → ∃ U, U ∈ L0 ∧ U none) := by
    match Classical.em (K none) with
    | Or.inl hKn =>
      let ⟨U, hUℱ, hUn⟩ := hcov none hKn
      refine ⟨[U], ?_, fun _ => ⟨U, List.Mem.head _, hUn⟩⟩
      intro V hV
      cases hV with
      | head => exact hUℱ
      | tail _ h => exact nomatch h
    | Or.inr hnKn => exact ⟨[], (fun _ h => nomatch h), (fun h => False.elim (hnKn h))⟩
  let ⟨L0, hL0ℱ, hL0cov⟩ := hnone
  match Classical.em (∃ n, K (some n)) with
  | Or.inr hnoNat =>
    refine ⟨L0, hL0ℱ, fun x hx => ?_⟩
    cases x with
    | none => exact hL0cov hx
    | some n => exact False.elim (hnoNat ⟨n, hx⟩)
  | Or.inl ⟨n0, hKn0⟩ =>
    let ⟨U1, hU1ℱ, hU1n0⟩ := hcov (some n0) hKn0
    have hU1cofin : ∃ N, ∀ n, N ≤ n → U1 (some n) := by
      match hℱ U1 hU1ℱ with
      | Or.inl hall => exact False.elim (hall n0 hU1n0)
      | Or.inr h => exact h
    let ⟨N, hN⟩ := hU1cofin
    let ⟨L1, hL1ℱ, hL1cov⟩ := cover_below K ℱ hcov N
    refine ⟨U1 :: (L0 ++ L1), ?_, ?_⟩
    · intro U hU
      cases hU with
      | head => exact hU1ℱ
      | tail _ hmem =>
        match List.mem_append.mp hmem with
        | Or.inl h0 => exact hL0ℱ U h0
        | Or.inr h1 => exact hL1ℱ U h1
    · intro x hx
      cases x with
      | none =>
        let ⟨U, hUL0, hUn⟩ := hL0cov hx
        exact ⟨U, List.Mem.tail _ (List.mem_append.mpr (Or.inl hUL0)), hUn⟩
      | some n =>
        match Nat.lt_or_ge n N with
        | Or.inl hlt =>
          let ⟨U, hUL1, hUn⟩ := hL1cov n hlt hx
          exact ⟨U, List.Mem.tail _ (List.mem_append.mpr (Or.inr hUL1)), hUn⟩
        | Or.inr hge =>
          exact ⟨U1, List.Mem.head _, hN n hge⟩

/-- Every subset of `CofinPlusSpace` is saturated. -/
private theorem cofinPlus_isSaturated (K : Option Nat → Prop) : CofinPlusSpace.IsSaturated K :=
  fun _ _ hx hle => (cofinPlus_specLe_eq.mp hle) ▸ hx

/-- `K_n = {some m | m ≥ n} ∪ {none}` in `K(CofinPlusSpace)`. -/
private def Kn (n : Nat) : CompactSat CofinPlusSpace where
  mem := fun x => x = none ∨ ∃ m, n ≤ m ∧ x = some m
  nonempty := ⟨none, Or.inl rfl⟩
  compact := cofinPlus_isCompact _
  saturated := cofinPlus_isSaturated _

/-- `{none}` in `K(CofinPlusSpace)`. -/
private def Knone : CompactSat CofinPlusSpace where
  mem := fun x => x = none
  nonempty := ⟨none, rfl⟩
  compact := cofinPlus_isCompact _
  saturated := cofinPlus_isSaturated _

/-- `𝒦 = {K_n | n ∈ ℕ}` in `P_S(CofinPlusSpace)`. -/
private def KFamily : CompactSat CofinPlusSpace → Prop :=
  fun K => ∃ n : Nat, K = Kn n

/-- `𝒦` is irreducible in `P_S(CofinPlusSpace)` because it is a descending chain. -/
private theorem KFamily_irreducible : (SmythSpace CofinPlusSpace).IsIrreducible KFamily := by
  refine ⟨⟨Kn 0, 0, rfl⟩, fun B C hB hC hBC => ?_⟩
  apply by_contradiction
  intro hnot
  have h1 : ¬ ∀ K, KFamily K → B K := fun h => hnot (Or.inl h)
  have h2 : ¬ ∀ K, KFamily K → C K := fun h => hnot (Or.inr h)
  let ⟨K1, hK1⟩ := exists_not_of_not_forall h1
  have hK1mem : KFamily K1 := by_contradiction fun hn => hK1 (fun hm => False.elim (hn hm))
  have hnBK1 : ¬ B K1 := fun h => hK1 (fun _ => h)
  let ⟨n1, hn1⟩ := hK1mem
  let ⟨K2, hK2⟩ := exists_not_of_not_forall h2
  have hK2mem : KFamily K2 := by_contradiction fun hn => hK2 (fun hm => False.elim (hn hm))
  have hnCK2 : ¬ C K2 := fun h => hK2 (fun _ => h)
  let ⟨n2, hn2⟩ := hK2mem
  let m := Nat.max n1 n2
  have hle1 : (SmythSpace CofinPlusSpace).specLe (Kn n1) (Kn m) :=
    smyth_specLe_iff.mpr fun x hx => match hx with
      | Or.inl h => Or.inl h
      | Or.inr ⟨k, hk, hxk⟩ => Or.inr ⟨k, Nat.le_trans (Nat.le_max_left n1 n2) hk, hxk⟩
  have hle2 : (SmythSpace CofinPlusSpace).specLe (Kn n2) (Kn m) :=
    smyth_specLe_iff.mpr fun x hx => match hx with
      | Or.inl h => Or.inl h
      | Or.inr ⟨k, hk, hxk⟩ => Or.inr ⟨k, Nat.le_trans (Nat.le_max_right n1 n2) hk, hxk⟩
  have hnBm : ¬ B (Kn m) :=
    (SmythSpace CofinPlusSpace).specLe_iff_open.mp hle1 _ hB (hn1 ▸ hnBK1)
  have hnCm : ¬ C (Kn m) :=
    (SmythSpace CofinPlusSpace).specLe_iff_open.mp hle2 _ hC (hn2 ▸ hnCK2)
  match hBC (Kn m) ⟨m, rfl⟩ with
  | Or.inl hBm => exact hnBm hBm
  | Or.inr hCm => exact hnCm hCm

/-- Minimal R-subset system generated by `KFamily ⊆ P_S(CofinPlusSpace)`. -/
private def CounterH : RSubsetSystem.{0} where
  H := fun Y B =>
    (∃ y : Y.Carrier, B = (fun z => z = y)) ∨
    (∃ g : CompactSat CofinPlusSpace → Y.Carrier,
      Top0Space.Continuous (SmythSpace CofinPlusSpace) Y g ∧
      B = Top0Space.image g KFamily)
  singletons := fun _ x => Or.inl ⟨x, rfl⟩
  irred := fun Y B hB => by
    match hB with
    | Or.inl ⟨y, hBy⟩ => subst hBy; exact Y.isIrreducible_singleton y
    | Or.inr ⟨g, hg, hBg⟩ => subst hBg; exact Top0Space.continuous_image_irreducible hg KFamily_irreducible
  map_mem := fun {Y Z} f hf B hB => by
    match hB with
    | Or.inl ⟨y, hBy⟩ =>
      subst hBy
      refine Or.inl ⟨f y, funext fun z => propext ⟨?_, ?_⟩⟩
      · intro ⟨x, hx, hfx⟩; exact hfx ▸ (hx ▸ rfl)
      · intro hz; exact ⟨y, rfl, hz.symm⟩
    | Or.inr ⟨g, hg, hBg⟩ =>
      subst hBg
      refine Or.inr ⟨fun K => f (g K), Top0Space.continuous_comp hg hf, funext fun z => propext ⟨?_, ?_⟩⟩
      · intro ⟨y, ⟨K, hK, hgy⟩, hfy⟩; exact ⟨K, hK, (congrArg f hgy).trans hfy⟩
      · intro ⟨K, hK, hfg⟩; exact ⟨g K, ⟨K, hK, rfl⟩, hfg⟩

/-- **Disproof of Proposition 4.7 of arXiv:2109.11299**:
    There exists an R-subset system `H : RSubsetSystem.{0}` that does NOT satisfy Property M. -/
theorem prop_4_7_counterexample : ∃ H : RSubsetSystem.{0}, ¬ HasPropertyM H := by
  refine ⟨CounterH, fun hPropM => ?_⟩
  let A : Option Nat → Prop := fun x => x ≠ none
  have hAclosed : CofinPlusSpace.IsClosed A := by
    change CofinPlusOpen (fun x => ¬ x ≠ none)
    have heq : (fun x : Option Nat => ¬ x ≠ none) = (fun x => x = none) :=
      funext fun x => propext ⟨fun h => by_contradiction fun hn => h hn, fun h hn => hn h⟩
    rw [heq]
    exact Or.inl fun _ h => nomatch h
  have hKmem : CounterH.H (SmythSpace CofinPlusSpace) KFamily := by
    refine Or.inr ⟨fun K => K, Top0Space.continuous_id _, funext fun K => propext ⟨?_, ?_⟩⟩
    · intro hK; exact ⟨K, hK, rfl⟩
    · intro ⟨K', hK', heq⟩; exact heq ▸ hK'
  have hAM : ∀ K, KFamily K → ∃ x, K.mem x ∧ A x := by
    intro K hK
    let ⟨n, hn⟩ := hK
    subst hn
    exact ⟨some n, Or.inr ⟨n, Nat.le_refl n, rfl⟩, fun h => nomatch h⟩
  have hres := hPropM CofinPlusSpace KFamily A hKmem hAclosed hAM
  -- Define L_m = {some k | m ≤ k} in K(CofinPlusSpace)
  let Lm : Nat → CompactSat CofinPlusSpace := fun m => {
    mem := fun x => ∃ k, m ≤ k ∧ x = some k
    nonempty := ⟨some m, m, Nat.le_refl m, rfl⟩
    compact := cofinPlus_isCompact _
    saturated := cofinPlus_isSaturated _
  }
  have hLm_in : ∀ m : Nat, ∃ K, KFamily K ∧
      ∀ x, (Lm m).mem x ↔ CofinPlusSpace.upSet (fun y => K.mem y ∧ A y) x := by
    intro m
    refine ⟨Kn m, ⟨m, rfl⟩, fun x => ?_⟩
    constructor
    · intro ⟨k, hmk, hxk⟩
      exact ⟨some k, ⟨Or.inr ⟨k, hmk, rfl⟩, fun h => nomatch h⟩,
        hxk ▸ CofinPlusSpace.specLe_refl _⟩
    · intro ⟨y, ⟨hKny, hAy⟩, hyx⟩
      have heq := cofinPlus_specLe_eq.mp hyx
      subst heq
      match hKny with
      | Or.inl h => exact False.elim (hAy h)
      | Or.inr h => exact h
  match hres with
  | Or.inl ⟨L0, hsing⟩ =>
    -- Contradiction: L_0 and L_1 are distinct elements in the set
    have h0 : Lm 0 = L0 := (congrFun hsing (Lm 0)).mp (hLm_in 0)
    have h1 : Lm 1 = L0 := (congrFun hsing (Lm 1)).mp (hLm_in 1)
    have h01 : Lm 0 = Lm 1 := h0.trans h1.symm
    have hmem0 : (Lm 0).mem (some 0) := ⟨0, Nat.le_refl 0, rfl⟩
    have hmem1 : (Lm 1).mem (some 0) := h01 ▸ hmem0
    let ⟨k, hk1, hk0⟩ := hmem1
    have : k = 0 := (Option.some.inj hk0).symm
    omega
  | Or.inr ⟨g, hgcont, himg⟩ =>
    -- Since Knone ⊆ Kn n for all n, Kn n ≤ Knone, hence g(Knone) ⊆ g(Kn n) for all n
    let ⟨x0, hx0⟩ := (g Knone).nonempty
    have hsub_all : ∀ m : Nat, (Lm m).mem x0 := by
      intro m
      have hLm_img : Top0Space.image g KFamily (Lm m) := (congrFun himg (Lm m)).mp (hLm_in m)
      let ⟨K, hK, hgK⟩ := hLm_img
      let ⟨n, hn⟩ := hK
      subst hn
      have hle : (SmythSpace CofinPlusSpace).specLe (Kn n) Knone :=
        smyth_specLe_iff.mpr fun x hx => Or.inl hx
      have hgle : (SmythSpace CofinPlusSpace).specLe (g (Kn n)) (g Knone) :=
        Top0Space.continuous_monotone hgcont hle
      have hx0_in : (g (Kn n)).mem x0 := smyth_specLe_iff.mp hgle x0 hx0
      exact hgK ▸ hx0_in
    -- Contradiction: x0 ∈ Lm 0 gives x0 = some k, then x0 ∈ Lm (k + 1) is impossible
    let ⟨k, _, hxk⟩ := hsub_all 0
    let ⟨k', hk', hxk'⟩ := hsub_all (k + 1)
    have : k = k' := Option.some.inj (hxk.symm.trans hxk')
    omega

end CounterexampleProp47

/-! ## Section 6: Affirmative Resolution of Question 1.5 (Equalizers of Super H-Sober Spaces) -/

section EqualizerTheorem

variable {X Y : Top0Space.{u}} (f g : X.Carrier → Y.Carrier)

/-- Subspace topology on the equalizer `E(f, g) = {x ∈ X | f x = g x}`. -/
def EqualizerSpace (X Y : Top0Space.{u}) (f g : X.Carrier → Y.Carrier) : Top0Space.{u} where
  Carrier := { x : X.Carrier // f x = g x }
  IsOpen V := ∃ U : X.Carrier → Prop, X.IsOpen U ∧ ∀ e, V e ↔ U e.1
  isOpen_univ := ⟨fun _ => True, X.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter := fun V1 V2 ⟨U1, hU1, h1⟩ ⟨U2, hU2, h2⟩ =>
    ⟨fun x => U1 x ∧ U2 x, X.isOpen_inter U1 U2 hU1 hU2,
     fun e => ⟨fun ⟨a, b⟩ => ⟨(h1 e).mp a, (h2 e).mp b⟩,
               fun ⟨a, b⟩ => ⟨(h1 e).mpr a, (h2 e).mpr b⟩⟩⟩
  isOpen_sUnion := fun ℱ hℱ => by
    let 𝒢 : (X.Carrier → Prop) → Prop := fun U =>
      X.IsOpen U ∧ ∃ V, ℱ V ∧ ∀ e, V e ↔ U e.1
    refine ⟨fun x => ∃ U, 𝒢 U ∧ U x, X.isOpen_sUnion 𝒢 (fun _ h => h.1), fun e => ?_⟩
    constructor
    · intro ⟨V, hVF, hVe⟩
      let ⟨U, hU, hVU⟩ := hℱ V hVF
      exact ⟨U, ⟨hU, V, hVF, hVU⟩, (hVU e).mp hVe⟩
    · intro ⟨U, ⟨_, V, hVF, hVU⟩, hUe⟩
      exact ⟨V, hVF, (hVU e).mpr hUe⟩
  t0 := fun e1 e2 h => by
    apply Subtype.ext
    apply X.t0 e1.1 e2.1
    intro U hU
    exact h (fun e => U e.1) ⟨U, hU, fun _ => Iff.rfl⟩

private def eqIncl (X Y : Top0Space.{u}) (f g : X.Carrier → Y.Carrier) :
    (EqualizerSpace X Y f g).Carrier → X.Carrier :=
  Subtype.val

private theorem continuous_eqIncl (X Y : Top0Space.{u}) (f g : X.Carrier → Y.Carrier) :
    Top0Space.Continuous (EqualizerSpace X Y f g) X (eqIncl X Y f g) :=
  fun U hU => ⟨U, hU, fun _ => Iff.rfl⟩

private theorem eq_specLe_iff {X Y : Top0Space.{u}} {f g : X.Carrier → Y.Carrier}
    {e1 e2 : (EqualizerSpace X Y f g).Carrier} :
    (EqualizerSpace X Y f g).specLe e1 e2 ↔ X.specLe e1.1 e2.1 := by
  constructor
  · intro h
    exact X.specLe_iff_open.mpr fun U hU hU1 =>
      (EqualizerSpace X Y f g).specLe_iff_open.mp h (fun e => U e.1) ⟨U, hU, fun _ => Iff.rfl⟩ hU1
  · intro h
    exact (EqualizerSpace X Y f g).specLe_iff_open.mpr fun V ⟨U, hU, hVU⟩ hV1 =>
      (hVU e2).mpr (X.specLe_iff_open.mp h U hU ((hVU e1).mp hV1))

/-- Finite intersection property for a nonempty chain of closed subsets of a compact set `M`. -/
private theorem compact_chain_inter_nonempty {X : Top0Space.{u}} {M : X.Carrier → Prop}
    (hM : X.IsCompact M) (𝒞 : (X.Carrier → Prop) → Prop)
    (hCne : ∃ B, 𝒞 B)
    (hCclosed : ∀ B, 𝒞 B → X.IsClosed B)
    (hCchain : ∀ B1 B2, 𝒞 B1 → 𝒞 B2 → (∀ x, B1 x → B2 x) ∨ (∀ x, B2 x → B1 x))
    (hCmeet : ∀ B, 𝒞 B → ∃ x, B x ∧ M x) :
    ∃ x, (∀ B, 𝒞 B → B x) ∧ M x := by
  apply by_contradiction
  intro hno
  have hcov : ∀ x, M x → ∃ U, (∃ B, 𝒞 B ∧ U = (fun y => ¬ B y)) ∧ U x := by
    intro x hx
    have hnotall : ¬ ∀ B, 𝒞 B → B x := fun hall => hno ⟨x, hall, hx⟩
    let ⟨B, hB⟩ := exists_not_of_not_forall hnotall
    have hCB : 𝒞 B := by_contradiction fun hn => hB (fun hc => False.elim (hn hc))
    have hnBx : ¬ B x := fun hBx => hB (fun _ => hBx)
    exact ⟨fun y => ¬ B y, ⟨B, hCB, rfl⟩, hnBx⟩
  let ℱ : (X.Carrier → Prop) → Prop := fun U => ∃ B, 𝒞 B ∧ U = (fun y => ¬ B y)
  have hℱ : ∀ U, ℱ U → X.IsOpen U := fun U ⟨B, hCB, hU⟩ => hU ▸ hCclosed B hCB
  let ⟨L, hLℱ, hLcov⟩ := hM ℱ hℱ hcov
  -- Show any finite list `L` of elements of `ℱ` has a single `B0 ∈ 𝒞` disjoint from `M`
  have hlist : ∀ L' : List (X.Carrier → Prop), (∀ U, U ∈ L' → ℱ U) →
      ∃ B0, 𝒞 B0 ∧ ∀ U, U ∈ L' → ∀ x, B0 x → ¬ U x := by
    intro L'
    induction L' with
    | nil =>
      intro _
      let ⟨B0, hB0⟩ := hCne
      exact ⟨B0, hB0, fun _ h => by cases h⟩
    | cons U Us ih =>
      intro hmem
      let ⟨B1, hCB1, hU1⟩ := hmem U (List.Mem.head _)
      let ⟨B2, hCB2, hB2⟩ := ih fun V hV => hmem V (List.Mem.tail _ hV)
      match hCchain B1 B2 hCB1 hCB2 with
      | Or.inl h12 =>
        refine ⟨B1, hCB1, fun V hV x hB1x => ?_⟩
        cases hV with
        | head => exact (congrFun hU1 x) ▸ fun h => h hB1x
        | tail _ hmem' => exact hB2 V hmem' x (h12 x hB1x)
      | Or.inr h21 =>
        refine ⟨B2, hCB2, fun V hV x hB2x => ?_⟩
        cases hV with
        | head => exact (congrFun hU1 x) ▸ fun h => h (h21 x hB2x)
        | tail _ hmem' => exact hB2 V hmem' x hB2x
  let ⟨B0, hCB0, hB0disj⟩ := hlist L hLℱ
  let ⟨x0, hB0x0, hMx0⟩ := hCmeet B0 hCB0
  let ⟨U, hUL, hUx0⟩ := hLcov x0 hMx0
  exact hB0disj U hUL x0 hB0x0 hUx0

/-- **Complete Affirmative Resolution of Question 1.5** (arXiv:2109.11299, lines 104–105;
    originally posed by X. Xu, Topology Appl. 289 (2021) 107548):
    For ANY R-subset system `H` (without assuming Property M), any super `H`-sober space `X`,
    any `T_0` space `Y`, and any continuous maps `f, g : X → Y`, the equalizer
    `E(f, g) = {x ∈ X | f x = g x}` (with the subspace topology) is super `H`-sober. -/
theorem question_1_5_equalizer_superHSober (H : RSubsetSystem.{u}) (X Y : Top0Space.{u})
    (hX : IsSuperHSober H X) (f g : X.Carrier → Y.Carrier)
    (hf : Top0Space.Continuous X Y f) (hg : Top0Space.Continuous X Y g) :
    IsSuperHSober H (EqualizerSpace X Y f g) := by
  let E := EqualizerSpace X Y f g
  let incl : E.Carrier → X.Carrier := eqIncl X Y f g
  have hincl : Top0Space.Continuous E X incl := continuous_eqIncl X Y f g
  intro ℳ hℳ
  -- Push ℳ forward along P_S(incl) : P_S(E) → P_S(X)
  let ℳX : CompactSat X → Prop := Top0Space.image (smythMap incl hincl) ℳ
  have hℳX : H.H (SmythSpace X) ℳX :=
    H.map_mem (X := SmythSpace E) (Y := SmythSpace X)
      (smythMap incl hincl) (continuous_smythMap hincl) ℳ hℳ
  -- Since X is super H-sober, ℳX has a generic point K* ∈ K(X)
  let ⟨Kstar, hKstar⟩ := hX ℳX hℳX
  -- Basic properties of Kstar:
  -- (a) Kstar ⊆ ↑_X M for every M ∈ ℳ
  have hKstar_sub : ∀ M, ℳ M → ∀ x, Kstar.mem x → X.upSet (Top0Space.image incl M.mem) x := by
    intro M hM
    have hcl : (SmythSpace X).closure ℳX (smythMap incl hincl M) :=
      (SmythSpace X).subset_closure ℳX ⟨M, hM, rfl⟩
    have hle : (SmythSpace X).specLe (smythMap incl hincl M) Kstar :=
      (hKstar (smythMap incl hincl M)).mp hcl
    exact smyth_specLe_iff.mp hle
  -- (b) For every open W in X, Kstar ⊆ W → ∃ M ∈ ℳ, M ⊆ W ∩ E
  have hKstar_open : ∀ W : X.Carrier → Prop, X.IsOpen W →
      (∀ x, Kstar.mem x → W x) → ∃ M, ℳ M ∧ ∀ e : E.Carrier, M.mem e → W e.1 := by
    intro W hW hKW
    have hKstar_cl : (SmythSpace X).closure ℳX Kstar :=
      (hKstar Kstar).mpr ((SmythSpace X).subset_closure _ rfl)
    let ⟨L, ⟨M, hM, hLM⟩, hLW⟩ := hKstar_cl (Box W) (smyth_isOpen_Box hW) hKW
    refine ⟨M, hM, fun e he => ?_⟩
    have hW1 : W (incl e) := (hLM ▸ hLW) (incl e) (X.subset_upSet _ ⟨e, he, rfl⟩)
    exact hW1
  -- (c) Kstar ∩ E ⊆ M for every M ∈ ℳ
  have hKstarE_sub : ∀ M, ℳ M → ∀ e : E.Carrier, Kstar.mem e.1 → M.mem e := by
    intro M hM e he
    let ⟨z, ⟨e', he', hze'⟩, hze⟩ := hKstar_sub M hM e.1 he
    change e'.1 = z at hze'
    have hleE : E.specLe e' e := eq_specLe_iff.mpr (hze' ▸ hze)
    exact M.saturated e' e he' hleE
  -- Key Claim: For every open U in X, if Kstar ∩ E ⊆ U then ∃ M ∈ ℳ, M ⊆ U ∩ E
  have hKey : ∀ U : X.Carrier → Prop, X.IsOpen U →
      (∀ e : E.Carrier, Kstar.mem e.1 → U e.1) →
      ∃ M, ℳ M ∧ ∀ e : E.Carrier, M.mem e → U e.1 := by
    intro U hU hKU
    apply by_contradiction
    intro hno
    let F : X.Carrier → Prop := fun x => ¬ U x
    have hFclosed : X.IsClosed F := X.isClosed_compl_of_isOpen hU
    have hFmeet : ∀ M, ℳ M → ∃ e : E.Carrier, F e.1 ∧ M.mem e := by
      intro M hM
      have hnotall : ¬ ∀ e : E.Carrier, M.mem e → U e.1 := fun hall => hno ⟨M, hM, hall⟩
      let ⟨e, he⟩ := exists_not_of_not_forall hnotall
      have hMe : M.mem e := by_contradiction fun hn => he (fun hm => False.elim (hn hm))
      have hnUe : ¬ U e.1 := fun hUe => he (fun _ => hUe)
      exact ⟨e, hnUe, hMe⟩
    -- Apply Zorn's Lemma to closed sets B ⊆ F meeting every M ∈ ℳ (ordered by reverse inclusion)
    let GoodB : Type u := { B : X.Carrier → Prop //
      X.IsClosed B ∧ (∀ x, B x → F x) ∧ ∀ M, ℳ M → ∃ e : E.Carrier, B e.1 ∧ M.mem e }
    let rle : GoodB → GoodB → Prop := fun B1 B2 => ∀ x, B2.1 x → B1.1 x
    have hrle_refl : ∀ B, rle B B := fun _ _ h => h
    have hrle_trans : ∀ {B1 B2 B3}, rle B1 B2 → rle B2 B3 → rle B1 B3 :=
      fun h12 h23 x h => h12 x (h23 x h)
    have hrle_antisymm : ∀ {B1 B2}, rle B1 B2 → rle B2 B1 → B1 = B2 := by
      intro B1 B2 h12 h21
      apply Subtype.ext
      exact funext fun x => propext ⟨h21 x, h12 x⟩
    have hGoodB_ne : Nonempty GoodB := ⟨⟨F, hFclosed, fun _ h => h, hFmeet⟩⟩
    have hGoodB_chain : ∀ C : GoodB → Prop, (∃ B, C B) →
        (∀ B1 B2, C B1 → C B2 → rle B1 B2 ∨ rle B2 B1) →
        ∃ u : GoodB, ∀ B, C B → rle B u := by
      intro C ⟨Binit, hBinit⟩ hC
      let 𝒞 : (X.Carrier → Prop) → Prop := fun S => ∃ B : GoodB, C B ∧ B.1 = S
      let B0 : X.Carrier → Prop := fun x => ∀ S, 𝒞 S → S x
      have hB0closed : X.IsClosed B0 := X.isClosed_sInter 𝒞 fun S ⟨B, _, hBS⟩ => hBS ▸ B.2.1
      have hB0subF : ∀ x, B0 x → F x := fun x hx => Binit.2.2.1 x (hx Binit.1 ⟨Binit, hBinit, rfl⟩)
      have hB0meet : ∀ M, ℳ M → ∃ e : E.Carrier, B0 e.1 ∧ M.mem e := by
        intro M hM
        have hMcompX : X.IsCompact (Top0Space.image incl M.mem) :=
          Top0Space.continuous_image_compact hincl M.compact
        have hCne : ∃ S, 𝒞 S := ⟨Binit.1, Binit, hBinit, rfl⟩
        have hCcl : ∀ S, 𝒞 S → X.IsClosed S := fun S ⟨B, _, hBS⟩ => hBS ▸ B.2.1
        have hCch : ∀ S1 S2, 𝒞 S1 → 𝒞 S2 → (∀ x, S1 x → S2 x) ∨ (∀ x, S2 x → S1 x) := by
          intro S1 S2 ⟨B1, hC1, h1⟩ ⟨B2, hC2, h2⟩
          subst h1; subst h2
          match hC B1 B2 hC1 hC2 with
          | Or.inl h => exact Or.inr h
          | Or.inr h => exact Or.inl h
        have hCmt : ∀ S, 𝒞 S → ∃ x, S x ∧ Top0Space.image incl M.mem x := by
          intro S ⟨B, _, hBS⟩
          let ⟨e, hBe, hMe⟩ := B.2.2.2 M hM
          exact ⟨e.1, hBS ▸ hBe, e, hMe, rfl⟩
        let ⟨x, hxB0, ⟨e, hMe, hex⟩⟩ :=
          compact_chain_inter_nonempty hMcompX 𝒞 hCne hCcl hCch hCmt
        change e.1 = x at hex
        exact ⟨e, hex ▸ hxB0, hMe⟩
      refine ⟨⟨B0, hB0closed, hB0subF, hB0meet⟩, fun B hCB x hx => hx B.1 ⟨B, hCB, rfl⟩⟩
    let ⟨Bmin, hBmin⟩ := zorn_poset rle hrle_refl hrle_trans hrle_antisymm hGoodB_ne hGoodB_chain
    -- Step 1: Bmin ∩ Kstar ≠ ∅
    have hBK_ne : ∃ x, Bmin.1 x ∧ Kstar.mem x := by
      apply by_contradiction
      intro hdisj
      have hKW : ∀ x, Kstar.mem x → ¬ Bmin.1 x := fun x hxK hxB => hdisj ⟨x, hxB, hxK⟩
      let ⟨M, hM, hMdisj⟩ := hKstar_open (fun x => ¬ Bmin.1 x) Bmin.2.1 hKW
      let ⟨e, hBe, hMe⟩ := Bmin.2.2.2 M hM
      exact hMdisj e hMe hBe
    let ⟨x, hxB, hxK⟩ := hBK_ne
    -- Step 2: cl({x}) ∈ GoodB and cl({x}) ⊆ Bmin, so by minimality Bmin = cl({x})
    let Clx : X.Carrier → Prop := X.closure (fun z => z = x)
    have hClx_closed : X.IsClosed Clx := X.isClosed_closure _
    have hClx_subB : ∀ y, Clx y → Bmin.1 y :=
      X.closure_minimal Bmin.2.1 fun y hy => hy ▸ hxB
    have hClx_subF : ∀ y, Clx y → F y := fun y hy => Bmin.2.2.1 y (hClx_subB y hy)
    have hClx_meet : ∀ M, ℳ M → ∃ e : E.Carrier, Clx e.1 ∧ M.mem e := by
      intro M hM
      let ⟨z, ⟨e, hMe, hze⟩, hzx⟩ := hKstar_sub M hM x hxK
      change e.1 = z at hze
      exact ⟨e, hze ▸ hzx, hMe⟩
    let ClxGood : GoodB := ⟨Clx, hClx_closed, hClx_subF, hClx_meet⟩
    have hBmin_eq : ClxGood = Bmin := hBmin ClxGood hClx_subB
    have hB_eq_Clx : ∀ y, Bmin.1 y ↔ Clx y := fun y =>
      congrFun (congrArg Subtype.val hBmin_eq.symm) y ▸ Iff.rfl
    -- Step 3: x ∉ E (i.e. f x ≠ g x), because x ∈ F = X \ U and Kstar ∩ E ⊆ U
    have hfg_ne : f x ≠ g x := by
      intro hfx
      have hUx : U x := hKU ⟨x, hfx⟩ hxK
      exact Bmin.2.2.1 x hxB hUx
    -- Step 4: Since Y is T_0, some open V in Y separates f x and g x
    have hsep : ∃ V : Y.Carrier → Prop, Y.IsOpen V ∧
        ((V (f x) ∧ ¬ V (g x)) ∨ (V (g x) ∧ ¬ V (f x))) := by
      apply by_contradiction
      intro hnosep
      apply hfg_ne
      apply Y.t0 (f x) (g x)
      intro V hV
      constructor
      · intro hVfx
        exact by_contradiction fun hnVgx => hnosep ⟨V, hV, Or.inl ⟨hVfx, hnVgx⟩⟩
      · intro hVgx
        exact by_contradiction fun hnVfx => hnosep ⟨V, hV, Or.inr ⟨hVgx, hnVfx⟩⟩
    -- Helper for both symmetric cases (f vs g)
    have hcontra : ∀ (p q : X.Carrier → Y.Carrier)
        (hp : Top0Space.Continuous X Y p) (hq : Top0Space.Continuous X Y q)
        (heqE : ∀ e : E.Carrier, p e.1 = q e.1)
        (V : Y.Carrier → Prop), Y.IsOpen V → V (p x) → ¬ V (q x) → False := by
      intro p q hp hq heqE V hV hVpx hnVqx
      let B1 : X.Carrier → Prop := fun y => Bmin.1 y ∧ ¬ V (p y)
      have hB1closed : X.IsClosed B1 :=
        X.isClosed_inter Bmin.2.1 (X.isClosed_compl_of_isOpen (hp V hV))
      have hB1subB : ∀ y, B1 y → Bmin.1 y := fun _ h => h.1
      have hB1subF : ∀ y, B1 y → F y := fun y hy => Bmin.2.2.1 y hy.1
      -- B1 cannot meet every M ∈ ℳ, else B1 = Bmin contradicting x ∈ Bmin \ B1
      have hB1_not_meet : ¬ ∀ M, ℳ M → ∃ e : E.Carrier, B1 e.1 ∧ M.mem e := by
        intro hmeet
        let B1Good : GoodB := ⟨B1, hB1closed, hB1subF, hmeet⟩
        have hB1eq : B1Good = Bmin := hBmin B1Good hB1subB
        have hB1x_eq : B1 x = Bmin.1 x := congrFun (congrArg Subtype.val hB1eq) x
        have hxB1 : B1 x := hB1x_eq.mpr hxB
        exact hxB1.2 hVpx
      let ⟨M1, hM1⟩ := exists_not_of_not_forall hB1_not_meet
      have hM1mem : ℳ M1 := by_contradiction fun hn => hM1 (fun hm => False.elim (hn hm))
      have hB1disj : ∀ e : E.Carrier, M1.mem e → ¬ B1 e.1 := fun e hMe hB1e =>
        hM1 (fun _ => ⟨e, hB1e, hMe⟩)
      -- Pick e1 ∈ Bmin ∩ M1
      let ⟨e1, hBe1, hMe1⟩ := Bmin.2.2.2 M1 hM1mem
      have hVpe1 : V (p e1.1) := by_contradiction fun hn => hB1disj e1 hMe1 ⟨hBe1, hn⟩
      have hVqe1 : V (q e1.1) := heqE e1 ▸ hVpe1
      -- Since e1 ∈ Bmin = cl({x}) and q⁻¹(V) is open, x ∈ q⁻¹(V), contradiction!
      have he1Clx : Clx e1.1 := (hB_eq_Clx e1.1).mp hBe1
      have hVqx : V (q x) := X.specLe_iff_open.mp he1Clx (fun y => V (q y)) (hq V hV) hVqe1
      exact hnVqx hVqx
    let ⟨V, hV, hcase⟩ := hsep
    match hcase with
    | Or.inl ⟨h1, h2⟩ => exact hcontra f g hf hg (fun e => e.2) V hV h1 h2
    | Or.inr ⟨h1, h2⟩ => exact hcontra g f hg hf (fun e => e.2.symm) V hV h1 h2
  -- Now construct K_E = Kstar ∩ E ∈ K(E) and show cl(ℳ) = cl({K_E}) in P_S(E)
  have hKE_nonempty : ∃ e : E.Carrier, Kstar.mem e.1 := by
    apply by_contradiction
    intro hno
    let ⟨M, _, hMempty⟩ := hKey (fun _ => False) X.isOpen_empty fun e he => hno ⟨e, he⟩
    let ⟨e, hMe⟩ := M.nonempty
    exact hMempty e hMe
  have hKE_compact : E.IsCompact (fun e => Kstar.mem e.1) := by
    intro ℱ hℱ hcov
    let 𝒢 : (X.Carrier → Prop) → Prop := fun U =>
      X.IsOpen U ∧ ∃ V, ℱ V ∧ ∀ e, V e ↔ U e.1
    let Uunion : X.Carrier → Prop := fun x => ∃ U, 𝒢 U ∧ U x
    have hUopen : X.IsOpen Uunion := X.isOpen_sUnion 𝒢 (fun _ h => h.1)
    have hKU : ∀ e : E.Carrier, Kstar.mem e.1 → Uunion e.1 := by
      intro e he
      let ⟨V, hVF, hVe⟩ := hcov e he
      let ⟨U, hU, hVU⟩ := hℱ V hVF
      exact ⟨U, ⟨hU, V, hVF, hVU⟩, (hVU e).mp hVe⟩
    let ⟨M, hM, hMU⟩ := hKey Uunion hUopen hKU
    have hMcov : ∀ e, M.mem e → ∃ V, ℱ V ∧ V e := by
      intro e hMe
      let ⟨U, ⟨_, V, hVF, hVU⟩, hUe⟩ := hMU e hMe
      exact ⟨V, hVF, (hVU e).mpr hUe⟩
    let ⟨L, hLℱ, hLcov⟩ := M.compact ℱ hℱ hMcov
    exact ⟨L, hLℱ, fun e he => hLcov e (hKstarE_sub M hM e he)⟩
  have hKE_sat : E.IsSaturated (fun e => Kstar.mem e.1) :=
    fun e1 e2 h1 hle => Kstar.saturated e1.1 e2.1 h1 (eq_specLe_iff.mp hle)
  let KE : CompactSat E := {
    mem := fun e => Kstar.mem e.1
    nonempty := hKE_nonempty
    compact := hKE_compact
    saturated := hKE_sat
  }
  refine ⟨KE, fun N => ?_⟩
  constructor
  · -- cl(ℳ) ⊆ cl({KE})
    intro hNcl
    have hℳ_sub : ∀ M, ℳ M → (SmythSpace E).closure (fun Z => Z = KE) M :=
      fun M hM => smyth_specLe_iff.mpr fun e he => hKstarE_sub M hM e he
    exact (SmythSpace E).closure_minimal ((SmythSpace E).isClosed_closure _) hℳ_sub N hNcl
  · -- cl({KE}) ⊆ cl(ℳ)
    intro hNle
    have hKE_cl : (SmythSpace E).closure ℳ KE := by
      intro W hW hWKE
      let ⟨V, ⟨U, hU, hVU⟩, hKEV, hsubW⟩ := hW KE hWKE
      have hKU : ∀ e : E.Carrier, Kstar.mem e.1 → U e.1 :=
        fun e he => (hVU e).mp (hKEV e he)
      let ⟨M, hM, hMU⟩ := hKey U hU hKU
      refine ⟨M, hM, hsubW M fun e hMe => (hVU e).mpr (hMU e hMe)⟩
    exact (SmythSpace E).closure_minimal ((SmythSpace E).isClosed_closure ℳ)
      (fun Z (hZ : Z = KE) => hZ ▸ hKE_cl) N hNle

end EqualizerTheorem

end SuperHSober

#print axioms SuperHSober.prop_4_7_counterexample
#print axioms SuperHSober.question_1_5_equalizer_superHSober
