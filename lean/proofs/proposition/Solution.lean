import Target


open Classical in
private lemma real_prod_le_prod {ι : Type} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hgj : 0 ≤ g j := le_trans (h0 j (Finset.mem_insert_self j s)) (hfg j (Finset.mem_insert_self j s))
    exact mul_le_mul (hfg j (Finset.mem_insert_self j s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hgj

open Classical in
private lemma real_one_le_prod {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using real_prod_le_prod s (fun _ => 1) f (fun _ _ => zero_le_one) h1

open Classical in
private lemma walk_induce_support_mem {V : Type} {G : SimpleGraph V} {S : Set V}
    {a b : S} (p : (G.induce S).Walk a b) {x : V}
    (hx : x ∈ (p.map (SimpleGraph.Embedding.induce (G := G) S).toHom).support) :
    x ∈ S := by
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
  rcases hx with ⟨y, _, rfl⟩
  exact y.2

open Classical in
private noncomputable def subtreePoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : ℂ) : ℂ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s : Finset V =>
    s.Nonempty ∧ (G.induce (↑s : Set V)).Connected), z ^ s.card

open Classical in
private noncomputable def locSubtreePoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (z : ℂ) : ℂ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s : Finset V =>
    v ∈ s ∧ (G.induce (↑s : Set V)).Connected), z ^ s.card

open Classical in
private noncomputable def delSubtreePoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (z : ℂ) : ℂ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s : Finset V =>
    s.Nonempty ∧ v ∉ s ∧ (G.induce (↑s : Set V)).Connected), z ^ s.card

open Classical in
private lemma subtreePoly_eq_target {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : ℂ) :
    let Subtrees := {s : Finset V // s.Nonempty ∧ (G.induce (↑s : Set V)).Connected}
    letI : Fintype Subtrees := Fintype.ofFinite Subtrees
    (∑ s : Subtrees, z ^ s.val.card) = subtreePoly G z := by
  classical
  dsimp only
  unfold subtreePoly
  let F := Finset.univ.filter (fun s : Finset V => s.Nonempty ∧ (G.induce (↑s : Set V)).Connected)
  rw [show Fintype.ofFinite {s : Finset V // s.Nonempty ∧ (G.induce (↑s : Set V)).Connected} =
    Subtype.fintype (fun s : Finset V => s.Nonempty ∧ (G.induce (↑s : Set V)).Connected) from Subsingleton.elim _ _]
  change (∑ s : {s : Finset V // s.Nonempty ∧ (G.induce (↑s : Set V)).Connected}, z ^ s.val.card) =
    ∑ s ∈ F, z ^ s.card
  rw [← Finset.sum_coe_sort F]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (α := Finset V) (fun x => by simp [F]))
    (fun s => z ^ s.val.card) (fun s => z ^ s.val.card) (fun _ => rfl)

open Classical in
private lemma subtreePoly_eq_loc_add_del {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (z : ℂ) :
    subtreePoly G z = locSubtreePoly G v z + delSubtreePoly G v z := by
  classical
  unfold subtreePoly locSubtreePoly delSubtreePoly
  have hdisj : Disjoint
      (Finset.univ.filter (fun s : Finset V => v ∈ s ∧ (G.induce (↑s : Set V)).Connected))
      (Finset.univ.filter (fun s : Finset V => s.Nonempty ∧ v ∉ s ∧ (G.induce (↑s : Set V)).Connected)) := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2
    exact h2.2.1 h1.1
  rw [← Finset.sum_union hdisj]
  congr 1
  ext s
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hc⟩
    by_cases hv : v ∈ s
    · exact Or.inl ⟨hv, hc⟩
    · exact Or.inr ⟨hne, hv, hc⟩
  · rintro (⟨hv, hc⟩ | ⟨hne, _, hc⟩)
    · exact ⟨⟨v, hv⟩, hc⟩
    · exact ⟨hne, hc⟩

private def branchSet {V : Type} (G : SimpleGraph V) (v u : V) : Set V :=
  {w : V | ∃ p : G.Walk u w, v ∉ p.support}

open Classical in
private lemma mem_branchSet_self {V : Type} {G : SimpleGraph V} {v u : V} (hadj : G.Adj v u) :
    u ∈ branchSet G v u :=
  ⟨SimpleGraph.Walk.nil, by simp [hadj.ne]⟩

open Classical in
private lemma not_mem_branchSet_root {V : Type} {G : SimpleGraph V} {v u : V} :
    v ∉ branchSet G v u := by
  rintro ⟨p, hp⟩
  exact hp p.end_mem_support

open Classical in
private lemma walk_cons_toPath_snd {V : Type} {G : SimpleGraph V} {v u w : V}
    (hadj : G.Adj v u) (p : G.Walk u w) (hv : v ∉ p.support) :
    ∃ q : G.Path u w, (SimpleGraph.Walk.cons hadj q.1).IsPath := by
  classical
  refine ⟨⟨p.toPath.1, p.toPath.2⟩, ?_⟩
  rw [SimpleGraph.Walk.cons_isPath_iff]
  refine ⟨p.toPath.2, ?_⟩
  intro hmem
  exact hv (SimpleGraph.Walk.support_toPath_subset_support p hmem)

open Classical in
private lemma branchSet_disjoint {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    {v u₁ u₂ w : V} (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂)
    (hw₁ : w ∈ branchSet G v u₁) (hw₂ : w ∈ branchSet G v u₂) : u₁ = u₂ := by
  rcases hw₁ with ⟨p₁, hp₁⟩
  rcases hw₂ with ⟨p₂, hp₂⟩
  rcases walk_cons_toPath_snd h₁ p₁ hp₁ with ⟨q₁, hq₁⟩
  rcases walk_cons_toPath_snd h₂ p₂ hp₂ with ⟨q₂, hq₂⟩
  have heq : SimpleGraph.Walk.cons h₁ q₁.1 = SimpleGraph.Walk.cons h₂ q₂.1 :=
    (hT.existsUnique_path v w).unique hq₁ hq₂
  have hsup := congrArg SimpleGraph.Walk.support heq
  simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup
  have h2 := hsup.2
  cases hq1 : q₁.1 <;> cases hq2 : q₂.1 <;> simp_all

open Classical in
private lemma branchSet_cover {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    {v w : V} (hw : w ≠ v) :
    ∃ u : V, G.Adj v u ∧ w ∈ branchSet G v u := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hadj q =>
    refine ⟨u, hadj, q, ?_⟩
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    exact hp.2

open Classical in
private lemma branchSet_adj_eq {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    {v u₁ u₂ w₁ w₂ : V} (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂)
    (hw₁ : w₁ ∈ branchSet G v u₁) (hw₂ : w₂ ∈ branchSet G v u₂)
    (hadj : G.Adj w₁ w₂) : u₁ = u₂ := by
  rcases hw₁ with ⟨p₁, hp₁⟩
  have hw₂_ne : w₂ ≠ v := fun heq => not_mem_branchSet_root (heq ▸ hw₂)
  have hmem : w₂ ∈ branchSet G v u₁ := by
    refine ⟨p₁.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
    rw [SimpleGraph.Walk.support_append]
    simp [hp₁, hw₂_ne.symm]
  exact branchSet_disjoint hT h₁ h₂ hmem hw₂

open Classical in
private lemma branchSet_isTree {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    {v u : V} (hadj : G.Adj v u) :
    (G.induce (branchSet G v u)).IsTree := by
  constructor
  · haveI : Nonempty (branchSet G v u) := ⟨⟨u, mem_branchSet_self hadj⟩⟩
    refine ⟨fun x y => ?_⟩
    have hreach : ∀ z : branchSet G v u,
        (G.induce (branchSet G v u)).Reachable ⟨u, mem_branchSet_self hadj⟩ z := by
      rintro ⟨z, ⟨p, hp⟩⟩
      have hall : ∀ x ∈ p.support, x ∈ branchSet G v u := by
        intro x hx
        refine ⟨p.takeUntil x hx, ?_⟩
        intro hv
        exact hp (SimpleGraph.Walk.support_takeUntil_subset_support p hx hv)
      exact ⟨p.induce (branchSet G v u) hall⟩
    exact (hreach x).symm.trans (hreach y)
  · intro x c hc
    have hc' : (c.map (SimpleGraph.Embedding.induce (G := G) (branchSet G v u)).toHom).IsCycle :=
      hc.map (SimpleGraph.Embedding.induce (G := G) (branchSet G v u)).injective
    exact hT.isAcyclic _ hc'

open Classical in
private lemma induced_walk_in_branch {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    {v u : V} (hadj : G.Adj v u) {s : Finset V} (hv : v ∉ s)
    (hc : (G.induce (↑s : Set V)).Connected) {w : V} (hws : w ∈ s)
    (hwb : w ∈ branchSet G v u) :
    ∀ x ∈ s, x ∈ branchSet G v u := by
  intro x hxs
  obtain ⟨p⟩ := hc ⟨w, hws⟩ ⟨x, hxs⟩
  let q : G.Walk w x := p.map (SimpleGraph.Embedding.induce (G := G) (↑s : Set V)).toHom
  have hqv : v ∉ q.support := fun hmem => hv (walk_induce_support_mem p hmem)
  rcases hwb with ⟨p₀, hp₀⟩
  refine ⟨p₀.append q, ?_⟩
  rw [SimpleGraph.Walk.support_append]
  intro hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact hp₀ h1
  · exact hqv (List.mem_of_mem_tail h2)

open Classical in
private lemma delSubtreePoly_eq_sum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (v : V) (z : ℂ) :
    delSubtreePoly G v z =
      ∑ u : {u : V // G.Adj v u},
        subtreePoly (G.induce (branchSet G v u.1)) z := by
  classical
  unfold delSubtreePoly subtreePoly
  let B (u : {u : V // G.Adj v u}) := branchSet G v u.1
  let mapS (u : {u : V // G.Adj v u}) (t : Finset (B u)) : Finset V :=
    t.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcard : ∀ u t, (mapS u t).card = t.card := fun u t => Finset.card_map _
  have hconn_iff : ∀ (u : {u : V // G.Adj v u}) (t : Finset (B u)),
      ((G.induce (B u)).induce (↑t : Set (B u))).Connected ↔
        (G.induce (↑(mapS u t) : Set V)).Connected := by
    intro u t
    let e : (↑t : Set (B u)) ≃ (↑(mapS u t) : Set V) :=
      { toFun := fun x => ⟨x.1.1, by simp [mapS, x.2]⟩
        invFun := fun y =>
          ⟨⟨y.1, by
              have hy := y.2
              simp only [mapS, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at hy
              rcases hy with ⟨a, _, hval⟩
              exact hval ▸ a.2⟩,
            by
              have hy := y.2
              simp only [mapS, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image] at hy
              rcases hy with ⟨a, ha, hval⟩
              have heq : (⟨y.1, hval ▸ a.2⟩ : B u) = a := Subtype.ext hval.symm
              simpa [heq] using ha⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl }
    have hiso : ((G.induce (B u)).induce (↑t : Set (B u))) ≃g (G.induce (↑(mapS u t) : Set V)) :=
      { toEquiv := e
        map_rel_iff' := fun {a b} => Iff.rfl }
    exact ⟨fun h => h.map hiso.toHom hiso.surjective,
      fun h => h.map hiso.symm.toHom hiso.symm.surjective⟩
  trans (∑ p ∈ (Finset.univ : Finset {u : V // G.Adj v u}).sigma (fun u =>
      Finset.univ.filter (fun s : Finset (branchSet G v u.1) =>
        s.Nonempty ∧ ((G.induce (branchSet G v u.1)).induce (↑s : Set (branchSet G v u.1))).Connected)),
      z ^ p.2.card)
  swap
  · exact (Finset.sum_sigma' (Finset.univ : Finset {u : V // G.Adj v u})
      (fun u => Finset.univ.filter (fun s : Finset (branchSet G v u.1) =>
        s.Nonempty ∧ ((G.induce (branchSet G v u.1)).induce (↑s : Set (branchSet G v u.1))).Connected))
      (fun _ s => z ^ s.card)).symm
  refine Finset.sum_bij (fun s hs =>
    let hs' := (Finset.mem_filter.mp hs).2
    let w := hs'.1.choose
    let hws := hs'.1.choose_spec
    let hwv : w ≠ v := fun heq => hs'.2.1 (heq ▸ hws)
    let u := (branchSet_cover hT hwv).choose
    let hu := (branchSet_cover hT hwv).choose_spec
    ⟨⟨u, hu.1⟩, s.attach.map ⟨fun x => ⟨x.1, induced_walk_in_branch hT hu.1 hs'.2.1 hs'.2.2 hws hu.2 x.1 x.2⟩,
      fun a b hab => Subtype.ext (Subtype.mk.inj hab)⟩⟩) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    set w := hs.1.choose
    set hws := hs.1.choose_spec
    set hwv : w ≠ v := fun heq => hs.2.1 (heq ▸ hws)
    set u := (branchSet_cover hT hwv).choose
    set hu := (branchSet_cover hT hwv).choose_spec
    set t : Finset (B ⟨u, hu.1⟩) :=
      s.attach.map ⟨fun x => ⟨x.1, induced_walk_in_branch hT hu.1 hs.2.1 hs.2.2 hws hu.2 x.1 x.2⟩,
        fun a b hab => Subtype.ext (Subtype.mk.inj hab)⟩
    have hms : mapS ⟨u, hu.1⟩ t = s := by
      ext x
      simp only [mapS, t, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩; exact hz
      · intro hx; exact ⟨⟨x, induced_walk_in_branch hT hu.1 hs.2.1 hs.2.2 hws hu.2 x hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨⟨w, hu.2⟩, ?_⟩
      simp only [t, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
      exact ⟨⟨w, hws⟩, rfl⟩
    · rw [hconn_iff, hms]
      exact hs.2.2
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    have hmap : ∀ (s : Finset V) (hs : s.Nonempty ∧ v ∉ s ∧ (G.induce (↑s : Set V)).Connected),
        let w := hs.1.choose
        let hws := hs.1.choose_spec
        let hwv : w ≠ v := fun heq => hs.2.1 (heq ▸ hws)
        let u := (branchSet_cover hT hwv).choose
        let hu := (branchSet_cover hT hwv).choose_spec
        mapS ⟨u, hu.1⟩ (s.attach.map ⟨fun x => ⟨x.1, induced_walk_in_branch hT hu.1 hs.2.1 hs.2.2 hws hu.2 x.1 x.2⟩,
          fun a b hab => Subtype.ext (Subtype.mk.inj hab)⟩) = s := by
      intro s hs
      ext x
      simp only [mapS, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩; exact hz
      · intro hx
        have hwv : hs.1.choose ≠ v := fun heq => hs.2.1 (by have h := hs.1.choose_spec; rwa [heq] at h)
        exact ⟨⟨x, induced_walk_in_branch hT (branchSet_cover hT hwv).choose_spec.1
          hs.2.1 hs.2.2 hs.1.choose_spec (branchSet_cover hT hwv).choose_spec.2 x hx⟩,
          ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    have h1 := hmap s₁ hs₁
    have h2 := hmap s₂ hs₂
    have h3 := congrArg (fun p : Σ u : {u : V // G.Adj v u}, Finset (B u) => mapS p.1 p.2) heq
    dsimp only at h3
    rw [h1, h2] at h3
    exact h3
  · rintro ⟨⟨u, hu⟩, t⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ht
    refine ⟨mapS ⟨u, hu⟩ t, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, (hconn_iff ⟨u, hu⟩ t).mp ht.2⟩
      · rcases ht.1 with ⟨x, hx⟩
        exact ⟨x.1, by simp [mapS, hx]⟩
      · intro hvm
        simp only [mapS, Finset.mem_map, Function.Embedding.coeFn_mk] at hvm
        rcases hvm with ⟨x, _, hxv⟩
        exact not_mem_branchSet_root (hxv ▸ x.2)
    · have hs : (mapS ⟨u, hu⟩ t).Nonempty ∧ v ∉ mapS ⟨u, hu⟩ t ∧
          (G.induce (↑(mapS ⟨u, hu⟩ t) : Set V)).Connected := by
        refine ⟨?_, ?_, (hconn_iff ⟨u, hu⟩ t).mp ht.2⟩
        · rcases ht.1 with ⟨x, hx⟩; exact ⟨x.1, by simp [mapS, hx]⟩
        · intro hvm
          simp only [mapS, Finset.mem_map, Function.Embedding.coeFn_mk] at hvm
          rcases hvm with ⟨x, _, hxv⟩
          exact not_mem_branchSet_root (hxv ▸ x.2)
      have hws : hs.1.choose ∈ mapS ⟨u, hu⟩ t := hs.1.choose_spec
      have hwb : hs.1.choose ∈ branchSet G v u := by
        simp only [mapS, Finset.mem_map, Function.Embedding.coeFn_mk] at hws
        rcases hws with ⟨x, _, hxw⟩
        exact hxw ▸ x.2
      have hwv : hs.1.choose ≠ v := fun heq => hs.2.1 (by have h := hs.1.choose_spec; rwa [heq] at h)
      have hueq : (branchSet_cover hT hwv).choose = u :=
        branchSet_disjoint hT
          (branchSet_cover hT hwv).choose_spec.1
          hu
          (branchSet_cover hT hwv).choose_spec.2
          hwb
      have heq_f : ∀ (u₁ u₂ : {u : V // G.Adj v u}) (h : u₁ = u₂) (t₁ : Finset (B u₁)) (t₂ : Finset (B u₂)),
          (∀ x : V, (∃ hx : x ∈ B u₁, ⟨x, hx⟩ ∈ t₁) ↔ (∃ hx : x ∈ B u₂, ⟨x, hx⟩ ∈ t₂)) → HEq t₁ t₂ := by
        rintro u₁ _ rfl t₁ t₂ hiff
        apply heq_of_eq; ext ⟨x, hx⟩
        simpa [hx] using hiff x
      refine Sigma.ext (Subtype.ext hueq) (heq_f _ _ (Subtype.ext hueq) _ _ fun x => ?_)
      constructor
      · rintro ⟨hx, hmem⟩
        simp only [Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and] at hmem
        rcases hmem with ⟨⟨y, hy⟩, hyx⟩
        have hyx' : y = x := congrArg Subtype.val hyx
        subst hyx'
        simp only [mapS, Finset.mem_map, Function.Embedding.coeFn_mk] at hy
        rcases hy with ⟨⟨z, hz⟩, hzt, hzy⟩
        subst hzy
        exact ⟨hz, hzt⟩
      · rintro ⟨hx, hxt⟩
        have hx1 : x ∈ B ⟨(branchSet_cover hT hwv).choose, (branchSet_cover hT hwv).choose_spec.1⟩ := by
          change x ∈ branchSet G v (branchSet_cover hT hwv).choose
          rw [hueq]; exact hx
        have hx' : x ∈ mapS ⟨u, hu⟩ t := Finset.mem_map.mpr ⟨⟨x, hx⟩, hxt, rfl⟩
        refine ⟨hx1, ?_⟩
        simp only [Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
        exact ⟨⟨x, hx'⟩, rfl⟩
  · intro s hs
    simp only [Finset.card_map, Finset.card_attach]

open Classical in
private lemma locSubtreePoly_eq_prod {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (v : V) (z : ℂ) :
    locSubtreePoly G v z =
      z * ∏ u : {u : V // G.Adj v u},
        (1 + locSubtreePoly (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ z) := by
  classical
  let U := {u : V // G.Adj v u}
  let B (u : U) := branchSet G v u.1
  let Opt (u : U) := {t : Finset (B u) // t = ∅ ∨ (⟨u.1, mem_branchSet_self u.2⟩ ∈ t ∧
    ((G.induce (B u)).induce (↑t : Set (B u))).Connected)}
  have hprod : ∀ u : U,
      (1 + locSubtreePoly (G.induce (B u)) ⟨u.1, mem_branchSet_self u.2⟩ z) =
        ∑ t : Opt u, z ^ t.1.card := by
    intro u
    unfold locSubtreePoly
    let F := Finset.univ.filter (fun t : Finset (B u) =>
      ⟨u.1, mem_branchSet_self u.2⟩ ∈ t ∧
        ((G.induce (B u)).induce (↑t : Set (B u))).Connected)
    let emb : {t // t ∈ F} ↪ Opt u :=
      ⟨fun x => ⟨x.1, Or.inr (Finset.mem_filter.mp x.2).2⟩,
        fun a b h => Subtype.ext (congrArg (fun p : Opt u => p.1) h)⟩
    have hsplit : (Finset.univ : Finset (Opt u)) = insert ⟨∅, Or.inl rfl⟩ (F.attach.map emb) := by
      ext ⟨t, ht⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Finset.mem_attach,
        true_and, true_iff, emb, Function.Embedding.coeFn_mk]
      rcases ht with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩, Subtype.ext rfl⟩
    rw [hsplit, Finset.sum_insert]
    · simp only [Finset.card_empty, pow_zero, Finset.sum_map, emb, Function.Embedding.coeFn_mk]
      congr 1
      exact (Finset.sum_attach F (fun t => z ^ t.card)).symm
    · simp only [Finset.mem_map, Finset.mem_attach, true_and, not_exists, emb,
        Function.Embedding.coeFn_mk]
      intro x hx
      have hne : x.1 ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_filter.mp x.2).2.1
      exact hne (congrArg (fun p : Opt u => p.1) hx)
  have hprod_all : (∏ u : U, (1 + locSubtreePoly (G.induce (B u)) ⟨u.1, mem_branchSet_self u.2⟩ z)) =
      ∏ u : U, ∑ t : Opt u, z ^ t.1.card := Finset.prod_congr rfl (fun u _ => hprod u)
  rw [hprod_all]
  rw [Fintype.prod_sum, Finset.mul_sum]
  unfold locSubtreePoly
  let combine (f : (u : U) → Opt u) : Finset V :=
    insert v (Finset.univ.biUnion fun u : U => (f u).1.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hcombine_card : ∀ f : (u : U) → Opt u,
      (combine f).card = 1 + ∑ u : U, (f u).1.card := by
    intro f
    unfold combine
    rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_biUnion]
      · simp only [Finset.card_map, add_comm]
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hw₁ hw₂
        rcases hw₁ with ⟨x₁, _, rfl⟩
        rcases hw₂ with ⟨x₂, _, hx⟩
        exact hne (Subtype.ext (branchSet_disjoint hT u₁.2 u₂.2 x₁.2 (hx ▸ x₂.2)))
    · simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
        Function.Embedding.coeFn_mk, true_and, not_exists]
      intro u x h
      exact not_mem_branchSet_root (h.2 ▸ x.2)
  have hcombine_conn : ∀ f : (u : U) → Opt u,
      (G.induce (↑(combine f) : Set V)).Connected := by
    intro f
    haveI : Nonempty (↑(combine f) : Set V) := ⟨⟨v, Finset.mem_insert_self v _⟩⟩
    refine ⟨fun a b => ?_⟩
    have hreach : ∀ a : (↑(combine f) : Set V),
        (G.induce (↑(combine f) : Set V)).Reachable ⟨v, Finset.mem_insert_self v _⟩ a := by
      rintro ⟨x, hx⟩
      by_cases hxv : x = v
      · subst hxv; exact SimpleGraph.Reachable.refl _
      · have hx' := Finset.mem_of_mem_insert_of_ne hx hxv
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
          Function.Embedding.coeFn_mk, true_and] at hx'
        rcases hx' with ⟨u, y, hy, rfl⟩
        rcases (f u).2 with hemp | ⟨hu_mem, hconn⟩
        · simp [hemp] at hy
        · obtain ⟨p⟩ := hconn ⟨⟨u.1, mem_branchSet_self u.2⟩, hu_mem⟩ ⟨y, hy⟩
          let incl : (↑(f u).1 : Set (B u)) → (↑(combine f) : Set V) :=
            fun z => ⟨z.1.1, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨u, Finset.mem_univ u, Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩)⟩
          let hhom : ((G.induce (B u)).induce (↑(f u).1 : Set (B u))) →g
              (G.induce (↑(combine f) : Set V)) :=
            ⟨incl, fun hadj => hadj⟩
          have hstep : (G.induce (↑(combine f) : Set V)).Adj
              ⟨v, Finset.mem_insert_self v _⟩
              (hhom ⟨⟨u.1, mem_branchSet_self u.2⟩, hu_mem⟩) := u.2
          exact ⟨SimpleGraph.Walk.cons hstep (p.map hhom)⟩
    exact (hreach a).symm.trans (hreach b)
  refine (Finset.sum_bij (fun f _ => combine f) ?_ ?_ ?_ ?_).symm
  · intro f _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.mem_insert_self v _, hcombine_conn f⟩
  · intro f₁ _ f₂ _ heq
    funext u
    apply Subtype.ext
    ext ⟨x, hx⟩
    have hmem_iff : ∀ f : (u : U) → Opt u,
        x ∈ combine f ↔ ⟨x, hx⟩ ∈ (f u).1 := by
      intro f
      unfold combine
      have hxv : x ≠ v := fun h => not_mem_branchSet_root (h ▸ hx)
      simp only [Finset.mem_insert, hxv, false_or, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_map, Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro ⟨u', y, hy, hxy⟩
        have hueq : u' = u := Subtype.ext (branchSet_disjoint hT u'.2 u.2 y.2 (hxy ▸ hx))
        subst hueq
        have : y = ⟨x, hx⟩ := Subtype.ext hxy
        exact this ▸ hy
      · intro hmem
        exact ⟨u, ⟨x, hx⟩, hmem, rfl⟩
    rw [← hmem_iff f₁, heq, hmem_iff f₂]
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    let slice (u : U) : Finset (B u) :=
      Finset.univ.filter fun x : B u => x.1 ∈ s
    have hslice_ok : ∀ u : U,
        slice u = ∅ ∨ (⟨u.1, mem_branchSet_self u.2⟩ ∈ slice u ∧
          ((G.induce (B u)).induce (↑(slice u) : Set (B u))).Connected) := by
      intro u
      by_cases hemp : slice u = ∅
      · exact Or.inl hemp
      · right
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hys : y.1 ∈ s := (Finset.mem_filter.mp hy).2
        have hu_in_s : u.1 ∈ s := by
          obtain ⟨q⟩ := hs.2 ⟨v, hs.1⟩ ⟨y.1, hys⟩
          let q' : G.Walk v y.1 := q.map (SimpleGraph.Embedding.induce (G := G) (↑s : Set V)).toHom
          have hyne : y.1 ≠ v := fun h => not_mem_branchSet_root (h ▸ y.2)
          obtain ⟨r, hrp, hr⟩ := hT.existsUnique_path v y.1
          have hq'sub : r.support ⊆ q'.support := by
            rw [← hr q'.toPath.1 q'.toPath.2]
            exact SimpleGraph.Walk.support_toPath_subset_support q'
          have hstep_ex : ∀ {a b : V} (p : G.Walk a b), b ≠ a → p.IsPath →
              ∃ u', G.Adj a u' ∧ b ∈ branchSet G a u' ∧ u' ∈ p.support := by
            intro a b p hba hp
            cases p with
            | nil => exact (hba rfl).elim
            | @cons _ u' _ hadj' tail =>
              refine ⟨u', hadj', ⟨tail, ?_⟩, by simp⟩
              rw [SimpleGraph.Walk.cons_isPath_iff] at hp
              exact hp.2
          obtain ⟨u', hadj', htu', hu'r⟩ := hstep_ex r hyne hrp
          have hueq : u' = u.1 := branchSet_disjoint hT hadj' u.2 htu' y.2
          have hu'mem : u' ∈ q'.support := hq'sub hu'r
          have hu'mem' : u' ∈ (q.map (SimpleGraph.Embedding.induce (G := G) (↑s : Set V)).toHom).support := hu'mem
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hu'mem'
          rcases hu'mem' with ⟨z, _, rfl⟩
          exact hueq ▸ z.2
        have hu_mem : ⟨u.1, mem_branchSet_self u.2⟩ ∈ slice u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_in_s⟩
        have hpath_to_u : ∀ x : B u, (hxs : x.1 ∈ s) →
            ∃ p : (G.induce (↑s : Set V)).Walk ⟨x.1, hxs⟩ ⟨u.1, hu_in_s⟩,
              ∀ z ∈ p.support, z.1 ∈ B u := by
          intro x hxs
          obtain ⟨p₀⟩ := hs.2 ⟨x.1, hxs⟩ ⟨u.1, hu_in_s⟩
          let p := p₀.toPath.1
          have hno_v : ⟨v, hs.1⟩ ∉ p.support := by
            intro hvmem
            let p' : G.Walk x.1 u.1 := p.map (SimpleGraph.Embedding.induce (G := G) (↑s : Set V)).toHom
            have hp'_path : p'.IsPath :=
              p₀.toPath.2.map (SimpleGraph.Embedding.induce (G := G) (↑s : Set V)).injective
            rcases x.2 with ⟨px, hpx⟩
            have huniq := (hT.existsUnique_path x.1 u.1).unique hp'_path px.reverse.toPath.2
            have hv_in_p' : v ∈ p'.support := by
              change v ∈ (p.map (SimpleGraph.Embedding.induce (G := G) (↑s : Set V)).toHom).support
              rw [SimpleGraph.Walk.support_map, List.mem_map]
              exact ⟨⟨v, hs.1⟩, hvmem, rfl⟩
            rw [huniq] at hv_in_p'
            have hv_in_px : v ∈ px.reverse.support := SimpleGraph.Walk.support_toPath_subset_support _ hv_in_p'
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv_in_px
            exact hpx hv_in_px
          refine ⟨p, ?_⟩
          intro z hz
          let pt := p.dropUntil z hz
          have hpt_v : v ∉ (pt.map (SimpleGraph.Embedding.induce (G := G) (↑s : Set V)).toHom).support := by
            intro hvm
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hvm
            rcases hvm with ⟨w, hw, hwv⟩
            have : w = ⟨v, hs.1⟩ := Subtype.ext hwv
            exact hno_v (SimpleGraph.Walk.support_dropUntil_subset p hz (this ▸ hw))
          let pt' : G.Walk z.1 u.1 := pt.map (SimpleGraph.Embedding.induce (G := G) (↑s : Set V)).toHom
          refine ⟨pt'.reverse, ?_⟩
          intro h
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
          exact hpt_v h
        haveI : Nonempty (↑(slice u) : Set (B u)) := ⟨⟨⟨u.1, mem_branchSet_self u.2⟩, hu_mem⟩⟩
        refine ⟨hu_mem, ⟨fun a b => ?_⟩⟩
        have hreach : ∀ a : (↑(slice u) : Set (B u)),
            ((G.induce (B u)).induce (↑(slice u) : Set (B u))).Reachable
              a ⟨⟨u.1, mem_branchSet_self u.2⟩, hu_mem⟩ := by
          rintro ⟨x, hx⟩
          have hxs : x.1 ∈ s := (Finset.mem_filter.mp hx).2
          obtain ⟨p, hp⟩ := hpath_to_u x hxs
          let liftWalk : ∀ {a b : (↑s : Set V)} (w : (G.induce (↑s : Set V)).Walk a b)
              (hw : ∀ z ∈ w.support, z.1 ∈ B u),
              ((G.induce (B u)).induce (↑(slice u) : Set (B u))).Walk
                ⟨⟨a.1, hw a w.start_mem_support⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
                ⟨⟨b.1, hw b w.end_mem_support⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩ := by
            intro a b w hw
            induction w with
            | nil => exact SimpleGraph.Walk.nil
            | @cons a c b hadj tail ih =>
              have hadj' : ((G.induce (B u)).induce (↑(slice u) : Set (B u))).Adj
                  ⟨⟨a.1, hw a (SimpleGraph.Walk.start_mem_support _)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
                  ⟨⟨c.1, hw c (List.mem_cons_of_mem _ tail.start_mem_support)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩⟩ := hadj
              exact SimpleGraph.Walk.cons hadj' (ih fun z hz => hw z (List.mem_cons_of_mem _ hz))
          exact ⟨liftWalk p hp⟩
        exact (hreach a).trans (hreach b).symm
    refine ⟨fun u => ⟨slice u, hslice_ok u⟩, Finset.mem_univ _, ?_⟩
    ext x
    unfold combine
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and, slice, Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨u, y, hy, rfl⟩)
      · exact hs.1
      · exact hy
    · intro hxs
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        obtain ⟨u, hu, hxb⟩ := branchSet_cover hT hxv
        exact ⟨⟨u, hu⟩, ⟨x, hxb⟩, hxs, rfl⟩
  · intro f _
    rw [hcombine_card f, pow_add, pow_one, Finset.prod_pow_eq_pow_sum]

open Classical in
private lemma card_branch_sum {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (v : V) :
    ∑ u : {u : V // G.Adj v u}, Fintype.card (branchSet G v u.1) = Fintype.card V - 1 := by
  classical
  let e : (Σ u : {u : V // G.Adj v u}, branchSet G v u.1) ≃ {w : V // w ≠ v} :=
    { toFun := fun p => ⟨p.2.1, fun h => not_mem_branchSet_root (h ▸ p.2.2)⟩
      invFun := fun w =>
        let h := branchSet_cover hT w.2
        ⟨⟨h.choose, h.choose_spec.1⟩, ⟨w.1, h.choose_spec.2⟩⟩
      left_inv := by
        rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
        have hwv : w ≠ v := fun heq => not_mem_branchSet_root (heq ▸ hw)
        have h := branchSet_cover hT hwv
        have hueq : h.choose = u := branchSet_disjoint hT h.choose_spec.1 hu h.choose_spec.2 hw
        refine Sigma.ext (Subtype.ext hueq) ?_
        exact (Subtype.heq_iff_coe_eq (fun _ => by simp [hueq])).mpr rfl
      right_inv := fun w => Subtype.ext rfl }
  have hcompl : Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
    have h1 := Fintype.card_subtype_compl (fun w : V => w = v)
    have h2 : Fintype.card {w : V // w = v} = 1 := Fintype.card_unique
    simpa [h2] using h1
  rw [← Fintype.card_sigma, Fintype.card_congr e, hcompl]

open Classical in
private lemma locSubtreePoly_norm_ge :
    ∀ (m : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.IsTree → Fintype.card V = m → 1 ≤ m →
      ∀ (v : V) (z : ℂ), 2 ≤ ‖z‖ →
        ‖z‖ * (‖z‖ - 1) ^ (m - 1) ≤ ‖locSubtreePoly G v z‖ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ G hT hcard hm v z hz
    rw [locSubtreePoly_eq_prod hT v z, norm_mul, norm_prod]
    have hsum := card_branch_sum hT v
    rw [hcard] at hsum
    have hterm : ∀ u : {u : V // G.Adj v u},
        (‖z‖ - 1) ^ Fintype.card (branchSet G v u.1) ≤
          ‖1 + locSubtreePoly (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ z‖ := by
      intro u
      set k := Fintype.card (branchSet G v u.1)
      have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨⟨u.1, mem_branchSet_self u.2⟩⟩
      have hk_le : k ≤ m - 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun u : {u : V // G.Adj v u} => Fintype.card (branchSet G v u.1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      have hk_lt : k < m := by omega
      have hih := ih k hk_lt (G.induce (branchSet G v u.1)) (branchSet_isTree hT u.2)
        rfl hk_pos ⟨u.1, mem_branchSet_self u.2⟩ z hz
      have htri : ‖locSubtreePoly (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ z‖ - 1 ≤
          ‖1 + locSubtreePoly (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ z‖ := by
        have h := norm_sub_norm_le (locSubtreePoly (G.induce (branchSet G v u.1))
          ⟨u.1, mem_branchSet_self u.2⟩ z) (-1)
        simpa [sub_neg_eq_add, add_comm] using h
      have hpow_ge : (‖z‖ - 1) ^ k ≤ ‖z‖ * (‖z‖ - 1) ^ (k - 1) - 1 := by
        have hk1 : k = (k - 1) + 1 := by omega
        have h1le : (1 : ℝ) ≤ (‖z‖ - 1) ^ (k - 1) := one_le_pow₀ (by linarith)
        conv_lhs => rw [hk1, pow_succ]
        nlinarith
      linarith
    have hprod_le : ∏ u : {u : V // G.Adj v u}, (‖z‖ - 1) ^ Fintype.card (branchSet G v u.1) ≤
        ∏ u : {u : V // G.Adj v u},
          ‖1 + locSubtreePoly (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ z‖ :=
      real_prod_le_prod Finset.univ _ _ (fun u _ => pow_nonneg (by linarith) _) (fun u _ => hterm u)
    rw [Finset.prod_pow_eq_pow_sum, hsum] at hprod_le
    exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg z)

open Classical in
private lemma Hc_antitone {ι : Type} (s : Finset ι) (c x y : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hx : ∀ i ∈ s, 1 < x i) (hxy : ∀ i ∈ s, x i ≤ y i) :
    (∑ i ∈ s, c i * y i) / (∏ i ∈ s, (y i - 1)) ≤
      (∑ i ∈ s, c i * x i) / (∏ i ∈ s, (x i - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hcs : ∀ i ∈ s, 0 ≤ c i := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have hxs : ∀ i ∈ s, 1 < x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxys : ∀ i ∈ s, x i ≤ y i := fun i hi => hxy i (Finset.mem_insert_of_mem hi)
    have hih := ih hcs hxs hxys
    have hcj : 0 ≤ c j := hc j (Finset.mem_insert_self j s)
    have hxj : 1 < x j := hx j (Finset.mem_insert_self j s)
    have hxyj : x j ≤ y j := hxy j (Finset.mem_insert_self j s)
    have hyj : 1 < y j := lt_of_lt_of_le hxj hxyj
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    have hPx_pos : 0 < ∏ i ∈ s, (x i - 1) :=
      Finset.prod_pos fun i hi => by linarith [hxs i hi]
    have hPy_pos : 0 < ∏ i ∈ s, (y i - 1) :=
      Finset.prod_pos fun i hi => by linarith [hxs i hi, hxys i hi]
    have hPx_le_Py : ∏ i ∈ s, (x i - 1) ≤ ∏ i ∈ s, (y i - 1) :=
      real_prod_le_prod s _ _ (fun i hi => by linarith [hxs i hi]) (fun i hi => by linarith [hxys i hi])
    have hAy_nn : 0 ≤ ∑ i ∈ s, c i * y i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hcs i hi) (by linarith [hxs i hi, hxys i hi])
    have hfrac_j : y j / (y j - 1) ≤ x j / (x j - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hinv_j : 1 / (y j - 1) ≤ 1 / (x j - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hinv_P : 1 / (∏ i ∈ s, (y i - 1)) ≤ 1 / (∏ i ∈ s, (x i - 1)) :=
      one_div_le_one_div_of_le hPx_pos hPx_le_Py
    have h1 : (c j * y j + ∑ i ∈ s, c i * y i) / ((y j - 1) * ∏ i ∈ s, (y i - 1)) =
        c j * (y j / (y j - 1)) * (1 / ∏ i ∈ s, (y i - 1)) +
          (1 / (y j - 1)) * ((∑ i ∈ s, c i * y i) / ∏ i ∈ s, (y i - 1)) := by
      field_simp
    have h2 : (c j * x j + ∑ i ∈ s, c i * x i) / ((x j - 1) * ∏ i ∈ s, (x i - 1)) =
        c j * (x j / (x j - 1)) * (1 / ∏ i ∈ s, (x i - 1)) +
          (1 / (x j - 1)) * ((∑ i ∈ s, c i * x i) / ∏ i ∈ s, (x i - 1)) := by
      field_simp
    rw [h1, h2]
    have ht1 : c j * (y j / (y j - 1)) * (1 / ∏ i ∈ s, (y i - 1)) ≤
        c j * (x j / (x j - 1)) * (1 / ∏ i ∈ s, (x i - 1)) := by
      have ha : c j * (y j / (y j - 1)) ≤ c j * (x j / (x j - 1)) :=
        mul_le_mul_of_nonneg_left hfrac_j hcj
      exact mul_le_mul ha hinv_P (by positivity) (by positivity)
    have ht2 : (1 / (y j - 1)) * ((∑ i ∈ s, c i * y i) / ∏ i ∈ s, (y i - 1)) ≤
        (1 / (x j - 1)) * ((∑ i ∈ s, c i * x i) / ∏ i ∈ s, (x i - 1)) :=
      mul_le_mul hinv_j hih (div_nonneg hAy_nn hPy_pos.le) (by positivity)
    linarith

open Classical in
private lemma nat_pow_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h4 : m < 4
    · have : m = 3 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := hsq
        _ ≤ 2 * 2 ^ m := by omega
        _ = 2 ^ (m + 1) := by ring

open Classical in
private lemma nat_pow_le_swap (k m : ℕ) (hk : 3 ≤ k) (hkm : k ≤ m) :
    m ^ k ≤ k ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : k = m + 1
    · subst heq; exact le_rfl
    · have hle : k ≤ m := by omega
      have hih := ih hle
      have hstep : ((m + 1 : ℝ) / (m : ℝ)) ^ k ≤ (k : ℝ) := by
        have hm_pos : 0 < m := by omega
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        have h1 : (m + 1 : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp
        rw [h1]
        have hexp : (1 + 1 / (m : ℝ)) ^ k ≤ Real.exp ((k : ℝ) / (m : ℝ)) := by
          calc (1 + 1 / (m : ℝ)) ^ k
              ≤ (Real.exp (1 / (m : ℝ))) ^ k :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) k
            _ = Real.exp ((k : ℝ) * (1 / (m : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp ((k : ℝ) / (m : ℝ)) := by ring_nf
        have hkm_le : (k : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hmpos]
          exact_mod_cast hle
        have hexp1 : Real.exp ((k : ℝ) / (m : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hkm_le
        have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hreal : ((m + 1 : ℕ) : ℝ) ^ k ≤ (k : ℝ) * ((m : ℕ) : ℝ) ^ k := by
        have hm_pos : 0 < m := by omega
        have hmpos : (0 : ℝ) < ((m : ℕ) : ℝ) ^ k := by positivity
        have := mul_le_mul_of_nonneg_right hstep hmpos.le
        rw [div_pow, div_mul_cancel₀ _ hmpos.ne'] at this
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hnat : (m + 1) ^ k ≤ k * m ^ k := by exact_mod_cast hreal
      calc (m + 1) ^ k ≤ k * m ^ k := hnat
        _ ≤ k * k ^ m := Nat.mul_le_mul_left k hih
        _ = k ^ (m + 1) := by ring

open Classical in
private lemma an_pow_le (n k : ℕ) (hn : 2 ≤ n) (hn4 : n ≠ 4) (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) :
    (((n - 1 : ℕ) : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ))) ^ k ≤ (k : ℝ) := by
  set m := n - 1
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  set a : ℝ := (m : ℝ) ^ (1 / (m : ℝ))
  have ha_nn : 0 ≤ a := by positivity
  have ham : a ^ m = (m : ℝ) := by
    rw [← Real.rpow_natCast a m, ← Real.rpow_mul (by positivity)]
    have : (1 / (m : ℝ)) * (m : ℝ) = 1 := one_div_mul_cancel hmpos.ne'
    rw [this, Real.rpow_one]
  suffices hpow : (a ^ k) ^ m ≤ (k : ℝ) ^ m by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by omega : m ≠ 0)
    linarith
  rw [← pow_mul, mul_comm k m, pow_mul, ham]
  have hnat : m ^ k ≤ k ^ m := by
    by_cases hk3 : 3 ≤ k
    · exact nat_pow_le_swap k m hk3 hkn
    · have hk2' : k = 2 := by omega
      subst hk2'
      by_cases hm4 : 4 ≤ m
      · exact nat_pow_le_two_pow m hm4
      · have : m = 2 := by omega
        rw [this]
  exact_mod_cast hnat

open Classical in
private lemma del_le_ratio (n : ℕ) (hn : 2 ≤ n) (hn4 : n ≠ 4)
    (z : ℂ) (hz : 1 + ((n - 1 : ℕ) : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ)) < ‖z‖) :
    let a : ℝ := ((n - 1 : ℕ) : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ))
    ∀ (m : ℕ), 1 ≤ m → m ≤ n →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        G.IsTree → Fintype.card V = m → ∀ v : V,
          ‖delSubtreePoly G v z‖ ≤ ((m - 1 : ℕ) : ℝ) / a ^ (m - 1) * ‖locSubtreePoly G v z‖ ∧
          (2 ≤ m → ‖delSubtreePoly G v z‖ < ((m - 1 : ℕ) : ℝ) / a ^ (m - 1) * ‖locSubtreePoly G v z‖) := by
  intro a m
  have ha1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n - 1)) (by positivity)
  have hz2 : 2 ≤ ‖z‖ := by linarith
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hmn V _ _ G hT hcard v
    by_cases hm2 : m = 1
    · subst hm2
      have hdel0 : delSubtreePoly G v z = 0 := by
        unfold delSubtreePoly
        apply Finset.sum_eq_zero
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rcases hs.1 with ⟨w, hw⟩
        have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact (hs.2.1 (Subsingleton.elim w v ▸ hw)).elim
      simp [hdel0]
    · have hm2' : 2 ≤ m := by omega
      have hstrict : ‖delSubtreePoly G v z‖ <
          ((m - 1 : ℕ) : ℝ) / a ^ (m - 1) * ‖locSubtreePoly G v z‖ := by
        let U := {u : V // G.Adj v u}
        let sz (u : U) : ℕ := Fintype.card (branchSet G v u.1)
        have hsum_sz : ∑ u : U, sz u = m - 1 := by
          have := card_branch_sum hT v
          rw [hcard] at this
          exact this
        have hsz_pos : ∀ u : U, 1 ≤ sz u := fun u =>
          Fintype.card_pos_iff.mpr ⟨⟨u.1, mem_branchSet_self u.2⟩⟩
        have hsz_lt : ∀ u : U, sz u < m := fun u => by
          have hle : sz u ≤ m - 1 := by
            rw [← hsum_sz]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
          omega
        let c (u : U) : ℝ := 1 + ((sz u - 1 : ℕ) : ℝ) / a ^ (sz u - 1)
        let x (u : U) : ℝ := (1 + a) * a ^ (sz u - 1)
        let y (u : U) : ℝ :=
          ‖locSubtreePoly (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ z‖
        have hdel_le : ‖delSubtreePoly G v z‖ ≤ ∑ u : U, c u * y u := by
          rw [delSubtreePoly_eq_sum hT v z]
          calc ‖∑ u : U, subtreePoly (G.induce (branchSet G v u.1)) z‖
              ≤ ∑ u : U, ‖subtreePoly (G.induce (branchSet G v u.1)) z‖ := norm_sum_le _ _
            _ ≤ ∑ u : U, c u * y u := by
                apply Finset.sum_le_sum
                intro u _
                rw [subtreePoly_eq_loc_add_del _ ⟨u.1, mem_branchSet_self u.2⟩ z]
                have hih := (ih (sz u) (hsz_lt u) (hsz_pos u) (by have := hsz_lt u; omega)
                  (G.induce (branchSet G v u.1)) (branchSet_isTree hT u.2) rfl
                  ⟨u.1, mem_branchSet_self u.2⟩).1
                calc ‖locSubtreePoly _ _ z + delSubtreePoly _ _ z‖
                    ≤ ‖locSubtreePoly _ _ z‖ + ‖delSubtreePoly _ _ z‖ := norm_add_le _ _
                  _ ≤ y u + ((sz u - 1 : ℕ) : ℝ) / a ^ (sz u - 1) * y u := by
                      linarith
                  _ = c u * y u := by dsimp only [c]; ring
        have hx_gt : ∀ u : U, 1 < x u := fun u => by
          dsimp only [x]
          have : (1 : ℝ) ≤ a ^ (sz u - 1) := one_le_pow₀ ha1
          nlinarith
        have hx_le_y : ∀ u : U, x u ≤ y u := fun u => by
          have hge := locSubtreePoly_norm_ge (sz u) (G.induce (branchSet G v u.1))
            (branchSet_isTree hT u.2) rfl (hsz_pos u) ⟨u.1, mem_branchSet_self u.2⟩ z hz2
          have h1 : x u ≤ ‖z‖ * (‖z‖ - 1) ^ (sz u - 1) := by
            dsimp only [x]
            have hpow : a ^ (sz u - 1) ≤ (‖z‖ - 1) ^ (sz u - 1) :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
            exact mul_le_mul (by linarith) hpow (by positivity) (norm_nonneg z)
          linarith
        have hloc_ge : ‖z‖ * ∏ u : U, (y u - 1) ≤ ‖locSubtreePoly G v z‖ := by
          rw [locSubtreePoly_eq_prod hT v z, norm_mul, norm_prod]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
          apply real_prod_le_prod
          · intro u _; linarith [hx_gt u, hx_le_y u]
          · intro u _
            have h := norm_sub_norm_le (locSubtreePoly (G.induce (branchSet G v u.1))
              ⟨u.1, mem_branchSet_self u.2⟩ z) (-1)
            simpa [sub_neg_eq_add, add_comm] using h
        have hPy_pos : 0 < ∏ u : U, (y u - 1) :=
          Finset.prod_pos fun u _ => by linarith [hx_gt u, hx_le_y u]
        have hPx_pos : 0 < ∏ u : U, (x u - 1) :=
          Finset.prod_pos fun u _ => by linarith [hx_gt u]
        have hHc := Hc_antitone Finset.univ c x y
          (fun u _ => by dsimp only [c]; positivity)
          (fun u _ => hx_gt u) (fun u _ => hx_le_y u)
        -- Evaluate Hc(x) / (1 + a) ≤ (m - 1) / a^(m - 1)
        let q (u : U) : ℝ := (x u - 1) / a ^ (sz u)
        have hq_ge : ∀ u : U, 1 ≤ q u := fun u => by
          dsimp only [q, x]
          rw [one_le_div (by positivity)]
          have hpow : a ^ sz u = a * a ^ (sz u - 1) := by
            have : sz u = (sz u - 1) + 1 := by have := hsz_pos u; omega
            conv_lhs => rw [this, pow_succ, mul_comm]
          have h1 : (1 : ℝ) ≤ a ^ (sz u - 1) := one_le_pow₀ ha1
          nlinarith
        have hterm_le : ∀ u : U, a ^ (sz u - 1) + ((sz u - 1 : ℕ) : ℝ) ≤ (sz u : ℝ) * q u := by
          intro u
          by_cases h1 : sz u = 1
          · simp only [q, x, h1, Nat.sub_self, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one,
              mul_one, add_zero]
            have : (1 + a - 1) / a = 1 := by rw [add_sub_cancel_left, div_self (by positivity)]
            linarith
          · have h2 : 2 ≤ sz u := by have := hsz_pos u; omega
            have hak : a ^ sz u ≤ (sz u : ℝ) := an_pow_le n (sz u) hn hn4 h2 (by have hlt := hsz_lt u; omega)
            have hpow : a ^ sz u = a * a ^ (sz u - 1) := by
              have : sz u = (sz u - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ, mul_comm]
            have ha_pos : 0 < a ^ sz u := by positivity
            have hsub : ((sz u - 1 : ℕ) : ℝ) = (sz u : ℝ) - 1 := by
              rw [Nat.cast_sub (hsz_pos u), Nat.cast_one]
            rw [hsub]
            dsimp only [q, x]
            rw [← mul_div_assoc, le_div_iff₀ ha_pos]
            have h1le : (1 : ℝ) ≤ a ^ (sz u - 1) := one_le_pow₀ ha1
            nlinarith
        have hsum_num : ∑ u : U, c u * x u =
            (1 + a) * ∑ u : U, (a ^ (sz u - 1) + ((sz u - 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro u _
          dsimp only [c, x]
          have hpos : (a ^ (sz u - 1)) ≠ 0 := by positivity
          field_simp
        have hprod_den : ∏ u : U, (x u - 1) = a ^ (m - 1) * ∏ u : U, q u := by
          rw [← hsum_sz, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro u _
          dsimp only [q]
          have hpos : (a ^ sz u) ≠ 0 := by positivity
          field_simp
        have hPq_pos : 0 < ∏ u : U, q u := Finset.prod_pos fun u _ => by linarith [hq_ge u]
        have hsum_bound : ∑ u : U, (a ^ (sz u - 1) + ((sz u - 1 : ℕ) : ℝ)) ≤
            ((m - 1 : ℕ) : ℝ) * ∏ u : U, q u := by
          calc ∑ u : U, (a ^ (sz u - 1) + ((sz u - 1 : ℕ) : ℝ))
              ≤ ∑ u : U, (sz u : ℝ) * q u := Finset.sum_le_sum fun u _ => hterm_le u
            _ ≤ ∑ u : U, (sz u : ℝ) * ∏ w : U, q w := by
                apply Finset.sum_le_sum
                intro u _
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hsplit : ∏ w : U, q w = q u * ∏ w ∈ Finset.univ.erase u, q w := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
                rw [hsplit]
                have h1 : (1 : ℝ) ≤ ∏ w ∈ Finset.univ.erase u, q w :=
                  real_one_le_prod _ _ fun w _ => hq_ge w
                nlinarith [hq_ge u]
            _ = (∑ u : U, (sz u : ℝ)) * ∏ w : U, q w := (Finset.sum_mul _ _ _).symm
            _ = ((m - 1 : ℕ) : ℝ) * ∏ w : U, q w := by
                congr 1; exact_mod_cast hsum_sz
        have hHc_bound : (∑ u : U, c u * x u) / (∏ u : U, (x u - 1)) ≤
            (1 + a) * (((m - 1 : ℕ) : ℝ) / a ^ (m - 1)) := by
          rw [hsum_num, hprod_den]
          rw [div_le_iff₀ (by positivity)]
          have ha_pos : (a ^ (m - 1)) ≠ 0 := by positivity
          calc (1 + a) * ∑ u : U, (a ^ (sz u - 1) + ((sz u - 1 : ℕ) : ℝ))
              ≤ (1 + a) * (((m - 1 : ℕ) : ℝ) * ∏ u : U, q u) :=
                mul_le_mul_of_nonneg_left hsum_bound (by positivity)
            _ = (1 + a) * (((m - 1 : ℕ) : ℝ) / a ^ (m - 1)) * (a ^ (m - 1) * ∏ u : U, q u) := by
                field_simp
        have hHc_y : (∑ u : U, c u * y u) ≤
            (1 + a) * (((m - 1 : ℕ) : ℝ) / a ^ (m - 1)) * ∏ u : U, (y u - 1) := by
          have := le_trans hHc hHc_bound
          rwa [div_le_iff₀ hPy_pos] at this
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
        have hratio_pos : 0 < ((m - 1 : ℕ) : ℝ) / a ^ (m - 1) := by positivity
        have hlt_z : (1 + a) * (((m - 1 : ℕ) : ℝ) / a ^ (m - 1)) * ∏ u : U, (y u - 1) <
            ‖z‖ * (((m - 1 : ℕ) : ℝ) / a ^ (m - 1)) * ∏ u : U, (y u - 1) := by
          have h1 : (1 + a) * (((m - 1 : ℕ) : ℝ) / a ^ (m - 1)) <
              ‖z‖ * (((m - 1 : ℕ) : ℝ) / a ^ (m - 1)) :=
            mul_lt_mul_of_pos_right hz hratio_pos
          exact mul_lt_mul_of_pos_right h1 hPy_pos
        calc ‖delSubtreePoly G v z‖
            ≤ ∑ u : U, c u * y u := hdel_le
          _ ≤ (1 + a) * (((m - 1 : ℕ) : ℝ) / a ^ (m - 1)) * ∏ u : U, (y u - 1) := hHc_y
          _ < ‖z‖ * (((m - 1 : ℕ) : ℝ) / a ^ (m - 1)) * ∏ u : U, (y u - 1) := hlt_z
          _ = ((m - 1 : ℕ) : ℝ) / a ^ (m - 1) * (‖z‖ * ∏ u : U, (y u - 1)) := by ring
          _ ≤ ((m - 1 : ℕ) : ℝ) / a ^ (m - 1) * ‖locSubtreePoly G v z‖ :=
              mul_le_mul_of_nonneg_left hloc_ge hratio_pos.le
      exact ⟨hstrict.le, fun _ => hstrict⟩

open Classical in
private lemma exists_deg_ge_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) (hcard : 3 ≤ Fintype.card V) :
    ∃ v : V, 2 ≤ Fintype.card {u : V // G.Adj v u} := by
  classical
  by_contra hall
  push_neg at hall
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hlt1 : Fintype.card {u : V // G.Adj v₀ u} ≤ 1 := by
    have := hall v₀; omega
  have hpos : 0 < Fintype.card {u : V // G.Adj v₀ u} := by
    have hne : ∃ w : V, w ≠ v₀ := by
      by_contra h
      push_neg at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [h a, h b]
      omega
    rcases hne with ⟨w, hw⟩
    obtain ⟨u, hu, _⟩ := branchSet_cover hT hw
    exact Fintype.card_pos_iff.mpr ⟨⟨u, hu⟩⟩
  have hcard1 : Fintype.card {u : V // G.Adj v₀ u} = 1 := by omega
  obtain ⟨⟨u₀, hu₀⟩⟩ := Fintype.card_pos_iff.mp hpos
  have hu₀_deg : Fintype.card {w : V // G.Adj u₀ w} ≤ 1 := by
    have := hall u₀; omega
  have hcov : ∀ w : V, w = v₀ ∨ w = u₀ := by
    intro w
    by_cases hwv : w = v₀
    · exact Or.inl hwv
    · right
      obtain ⟨u, hu, hwb⟩ := branchSet_cover hT hwv
      have hueq : (⟨u, hu⟩ : {u : V // G.Adj v₀ u}) = ⟨u₀, hu₀⟩ := by
        have hsub : Subsingleton {u : V // G.Adj v₀ u} :=
          Fintype.card_le_one_iff_subsingleton.mp hlt1
        exact Subsingleton.elim _ _
      have hu' : u = u₀ := congrArg Subtype.val hueq
      rw [hu'] at hwb
      rcases hwb with ⟨p, hp⟩
      cases p with
      | nil => rfl
      | @cons _ w' _ hadj' _ =>
        have hsub2 : Subsingleton {w : V // G.Adj u₀ w} :=
          Fintype.card_le_one_iff_subsingleton.mp hu₀_deg
        have hw'eq : (⟨w', hadj'⟩ : {w : V // G.Adj u₀ w}) = ⟨v₀, hu₀.symm⟩ :=
          Subsingleton.elim _ _
        have : w' = v₀ := congrArg Subtype.val hw'eq
        subst this
        exact (hp (by simp)).elim
  have hle2 : Fintype.card V ≤ 2 := by
    have hsub : (Finset.univ : Finset V) ⊆ {v₀, u₀} := by
      intro w _
      rcases hcov w with rfl | rfl <;> simp
    have := Finset.card_le_card hsub
    have h2 : ({v₀, u₀} : Finset V).card ≤ 2 := Finset.card_le_two
    simpa using le_trans this h2
  omega

open Classical in
private lemma case_n4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hT : G.IsTree) (hcard : Fintype.card V = 4)
    (z : ℂ) (hz : 1 + (3 : ℝ) ^ (1 / (3 : ℝ)) < ‖z‖) :
    subtreePoly G z ≠ 0 := by
  classical
  set a : ℝ := (3 : ℝ) ^ (1 / (3 : ℝ))
  have ha_pos : 0 < a := by positivity
  have ha3 : a ^ 3 = 3 := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have ha1 : 1 < a := by
    by_contra h
    push_neg at h
    have : a ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ ha_pos.le h 3
    linarith
  have hz2 : 2 ≤ ‖z‖ := by linarith
  obtain ⟨v, hv2⟩ := exists_deg_ge_two hT (by omega)
  let U := {u : V // G.Adj v u}
  let sz (u : U) : ℕ := Fintype.card (branchSet G v u.1)
  have hsum_sz : ∑ u : U, sz u = 3 := by
    have := card_branch_sum hT v
    rw [hcard] at this
    exact this
  have hsz_pos : ∀ u : U, 1 ≤ sz u := fun u =>
    Fintype.card_pos_iff.mpr ⟨⟨u.1, mem_branchSet_self u.2⟩⟩
  have hsz_le2 : ∀ u : U, sz u ≤ 2 := by
    intro u
    have hother : 1 ≤ ∑ w ∈ Finset.univ.erase u, sz w := by
      have hne : (Finset.univ.erase u).Nonempty := by
        have hU2 : 2 ≤ Fintype.card U := hv2
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        omega
      obtain ⟨w, hw⟩ := hne
      calc 1 ≤ sz w := hsz_pos w
        _ ≤ ∑ x ∈ Finset.univ.erase u, sz x :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
    have hadd : sz u + ∑ w ∈ Finset.univ.erase u, sz w = 3 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      exact hsum_sz
    omega
  -- For any branch of size 1, del = 0; for size 2, |del| / |loc| ≤ 1 / (‖z‖ - 1) ≤ 1 / a
  let c (u : U) : ℝ := if sz u = 1 then 1 else 1 + 1 / a
  let x (u : U) : ℝ := (1 + a) * a ^ (sz u - 1)
  let y (u : U) : ℝ :=
    ‖locSubtreePoly (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ z‖
  have hdel_le : ‖delSubtreePoly G v z‖ ≤ ∑ u : U, c u * y u := by
    rw [delSubtreePoly_eq_sum hT v z]
    calc ‖∑ u : U, subtreePoly (G.induce (branchSet G v u.1)) z‖
        ≤ ∑ u : U, ‖subtreePoly (G.induce (branchSet G v u.1)) z‖ := norm_sum_le _ _
      _ ≤ ∑ u : U, c u * y u := by
          apply Finset.sum_le_sum
          intro u _
          rw [subtreePoly_eq_loc_add_del _ ⟨u.1, mem_branchSet_self u.2⟩ z]
          by_cases h1 : sz u = 1
          · have hdel0 : delSubtreePoly (G.induce (branchSet G v u.1))
                ⟨u.1, mem_branchSet_self u.2⟩ z = 0 := by
              unfold delSubtreePoly
              apply Finset.sum_eq_zero
              intro s hs
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
              rcases hs.1 with ⟨w, hw⟩
              have h1' : Fintype.card (branchSet G v u.1) = 1 := h1
              have hsub : Subsingleton (branchSet G v u.1) :=
                Fintype.card_le_one_iff_subsingleton.mp (by omega)
              have hweq : w = ⟨u.1, mem_branchSet_self u.2⟩ := Subsingleton.elim _ _
              exact (hs.2.1 (hweq ▸ hw)).elim
            simp [c, h1, hdel0, y]
          · have h2 : sz u = 2 := by have := hsz_pos u; have := hsz_le2 u; omega
            have hT' := branchSet_isTree hT u.2
            have hdel2 : ‖delSubtreePoly (G.induce (branchSet G v u.1))
                ⟨u.1, mem_branchSet_self u.2⟩ z‖ ≤ (1 / a) * y u := by
              -- Use del_le_ratio with n = 2? Even simpler: branch has 2 vertices, del = z, loc = z*(1+z)
              have hdeg : Fintype.card {w : branchSet G v u.1 //
                  (G.induce (branchSet G v u.1)).Adj ⟨u.1, mem_branchSet_self u.2⟩ w} = 1 := by
                have h2' : Fintype.card (branchSet G v u.1) = 2 := h2
                have hcs := card_branch_sum hT' ⟨u.1, mem_branchSet_self u.2⟩
                rw [h2'] at hcs
                have hle : Fintype.card {w : branchSet G v u.1 //
                    (G.induce (branchSet G v u.1)).Adj ⟨u.1, mem_branchSet_self u.2⟩ w} ≤ 1 := by
                  have hge : ∑ w : {w : branchSet G v u.1 //
                      (G.induce (branchSet G v u.1)).Adj ⟨u.1, mem_branchSet_self u.2⟩ w}, 1 ≤
                      ∑ w : {w : branchSet G v u.1 //
                      (G.induce (branchSet G v u.1)).Adj ⟨u.1, mem_branchSet_self u.2⟩ w},
                      Fintype.card (branchSet (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ w.1) :=
                    Finset.sum_le_sum fun w _ =>
                      Fintype.card_pos_iff.mpr ⟨⟨w.1, mem_branchSet_self w.2⟩⟩
                  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hge
                  exact hge.trans hcs.le
                have hge1 : 1 ≤ Fintype.card {w : branchSet G v u.1 //
                    (G.induce (branchSet G v u.1)).Adj ⟨u.1, mem_branchSet_self u.2⟩ w} := by
                  have hne : ∃ w : branchSet G v u.1, w ≠ ⟨u.1, mem_branchSet_self u.2⟩ := by
                    have h2' : Fintype.card (branchSet G v u.1) = 2 := h2
                    by_contra h
                    push_neg at h
                    have : Fintype.card (branchSet G v u.1) ≤ 1 :=
                      Fintype.card_le_one_iff.mpr fun p q => by rw [h p, h q]
                    omega
                  rcases hne with ⟨w, hw⟩
                  obtain ⟨w', hw', _⟩ := branchSet_cover hT' hw
                  exact Fintype.card_pos_iff.mpr ⟨⟨w', hw'⟩⟩
                omega
              -- Apply del_le_ratio? No, just directly compute del = z and |loc| >= ‖z‖ * (‖z‖ - 1)!
              have hdel_norm : ‖delSubtreePoly (G.induce (branchSet G v u.1))
                  ⟨u.1, mem_branchSet_self u.2⟩ z‖ = ‖z‖ := by
                rw [delSubtreePoly_eq_sum hT']
                obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hdeg
                trans ‖subtreePoly ((G.induce (branchSet G v u.1)).induce
                    (branchSet (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ w₀.1)) z‖
                · congr 1
                  convert Fintype.sum_eq_single w₀ (fun w hne => absurd (hw₀ w) hne)
                have hcard_b : Fintype.card (branchSet (G.induce (branchSet G v u.1))
                    ⟨u.1, mem_branchSet_self u.2⟩ w₀.1) = 1 := by
                  have h2' : Fintype.card (branchSet G v u.1) = 2 := h2
                  have hcs := card_branch_sum hT' ⟨u.1, mem_branchSet_self u.2⟩
                  rw [h2'] at hcs
                  trans (∑ w : {w : branchSet G v u.1 //
                      (G.induce (branchSet G v u.1)).Adj ⟨u.1, mem_branchSet_self u.2⟩ w},
                      Fintype.card (branchSet (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ w.1))
                  · symm
                    convert Fintype.sum_eq_single w₀ (fun w hne => absurd (hw₀ w) hne)
                  · convert hcs
                obtain ⟨b₀, hb₀⟩ := Fintype.card_eq_one_iff.mp hcard_b
                have hsp : subtreePoly ((G.induce (branchSet G v u.1)).induce
                    (branchSet (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ w₀.1)) z = z := by
                  unfold subtreePoly
                  have hf : Finset.univ.filter (fun s : Finset (branchSet (G.induce (branchSet G v u.1))
                      ⟨u.1, mem_branchSet_self u.2⟩ w₀.1) =>
                      s.Nonempty ∧ (((G.induce (branchSet G v u.1)).induce
                        (branchSet (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ w₀.1)).induce
                        (↑s : Set (branchSet (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ w₀.1))).Connected) =
                      {Finset.univ} := by
                    ext s
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    constructor
                    · rintro ⟨⟨x, hx⟩, _⟩
                      ext y
                      simp only [Finset.mem_univ, iff_true]
                      have hyx : y = x := (hb₀ y).trans (hb₀ x).symm
                      exact hyx ▸ hx
                    · rintro rfl
                      haveI : Nonempty (↑(Finset.univ : Finset (branchSet (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ w₀.1)) : Set _) := ⟨⟨b₀, Finset.mem_univ _⟩⟩
                      exact ⟨⟨b₀, Finset.mem_univ _⟩, ⟨fun p q => by
                        have : p = q := Subtype.ext ((hb₀ p.1).trans (hb₀ q.1).symm)
                        rw [this]⟩⟩
                  trans (∑ s ∈ ({Finset.univ} : Finset (Finset (branchSet (G.induce (branchSet G v u.1))
                      ⟨u.1, mem_branchSet_self u.2⟩ w₀.1))), z ^ s.card)
                  · congr 1
                  · rw [Finset.sum_singleton, Finset.card_univ, hcard_b, pow_one]
                exact congrArg norm hsp
              have hloc_ge := locSubtreePoly_norm_ge 2 (G.induce (branchSet G v u.1))
                hT' h2 (by omega) ⟨u.1, mem_branchSet_self u.2⟩ z hz2
              rw [hdel_norm]
              have h1 : ‖z‖ ≤ (1 / a) * (‖z‖ * (‖z‖ - 1)) := by
                have hpos : 0 < ‖z‖ := by linarith
                rw [show (1 / a) * (‖z‖ * (‖z‖ - 1)) = ‖z‖ * ((‖z‖ - 1) / a) by ring]
                have : 1 ≤ (‖z‖ - 1) / a := by
                  rw [one_le_div ha_pos]; linarith
                nlinarith
              have h2' : (1 / a) * (‖z‖ * (‖z‖ - 1)) ≤ (1 / a) * y u := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                simpa using hloc_ge
              linarith
            have htri := norm_add_le
              (locSubtreePoly (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ z)
              (delSubtreePoly (G.induce (branchSet G v u.1)) ⟨u.1, mem_branchSet_self u.2⟩ z)
            simp only [c, h1, ↓reduceIte]
            linarith
  have hx_gt : ∀ u : U, 1 < x u := fun u => by
    dsimp only [x]
    have : (1 : ℝ) ≤ a ^ (sz u - 1) := one_le_pow₀ ha1.le
    nlinarith
  have hx_le_y : ∀ u : U, x u ≤ y u := fun u => by
    have hge := locSubtreePoly_norm_ge (sz u) (G.induce (branchSet G v u.1))
      (branchSet_isTree hT u.2) rfl (hsz_pos u) ⟨u.1, mem_branchSet_self u.2⟩ z hz2
    have h1 : x u ≤ ‖z‖ * (‖z‖ - 1) ^ (sz u - 1) := by
      dsimp only [x]
      have hpow : a ^ (sz u - 1) ≤ (‖z‖ - 1) ^ (sz u - 1) :=
        pow_le_pow_left₀ ha_pos.le (by linarith) _
      exact mul_le_mul (by linarith) hpow (by positivity) (norm_nonneg z)
    linarith
  have hloc_ge : ‖z‖ * ∏ u : U, (y u - 1) ≤ ‖locSubtreePoly G v z‖ := by
    rw [locSubtreePoly_eq_prod hT v z, norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
    apply real_prod_le_prod
    · intro u _; linarith [hx_gt u, hx_le_y u]
    · intro u _
      have h := norm_sub_norm_le (locSubtreePoly (G.induce (branchSet G v u.1))
        ⟨u.1, mem_branchSet_self u.2⟩ z) (-1)
      simpa [sub_neg_eq_add, add_comm] using h
  have hPy_pos : 0 < ∏ u : U, (y u - 1) :=
    Finset.prod_pos fun u _ => by linarith [hx_gt u, hx_le_y u]
  have hPx_pos : 0 < ∏ u : U, (x u - 1) :=
    Finset.prod_pos fun u _ => by linarith [hx_gt u]
  have hHc := Hc_antitone Finset.univ c x y
    (fun u _ => by dsimp only [c]; split_ifs <;> positivity)
    (fun u _ => hx_gt u) (fun u _ => hx_le_y u)
  -- Check Hc(x) ≤ 1 + a for both possible partitions of 3 into parts in {1, 2}:
  -- Case 1: all sz u = 1 (3 parts of size 1): Hc(x) = 3*(1+a) / a^3 = 1 + a.
  -- Case 2: one part of size 2 and one part of size 1:
  --   Hc(x) = ((1+a) + (1+1/a)*(1+a)*a) / (a * ((1+a)*a - 1)) = (1+a)*(a + 2) / (a^3 + a^2 - a)
  --   = (1+a)*(a + 2) / (3 + a^2 - a) < 1 + a since (a - 1)^2 > 0!
  have hHc_bound : (∑ u : U, c u * x u) / (∏ u : U, (x u - 1)) ≤ 1 + a := by
    rw [div_le_iff₀ hPx_pos]
    by_cases hall1 : ∀ u : U, sz u = 1
    · have hcardU : Fintype.card U = 3 := by
        have := hsum_sz
        simp_rw [hall1] at this
        simpa using this
      have hL : ∑ u : U, c u * x u = 3 * (1 + a) := by
        have : ∀ u : U, c u * x u = 1 + a := fun u => by simp [c, x, hall1 u]
        simp_rw [this]
        simp [Finset.sum_const, hcardU]; ring
      have hR : ∏ u : U, (x u - 1) = a ^ 3 := by
        have : ∀ u : U, x u - 1 = a := fun u => by simp [x, hall1 u]
        simp_rw [this]
        simp [Finset.prod_const, hcardU]
      rw [hL, hR, ha3]
      linarith
    · push_neg at hall1
      obtain ⟨u₂, hu₂⟩ := hall1
      have hsz2 : sz u₂ = 2 := by have := hsz_pos u₂; have := hsz_le2 u₂; omega
      have hrem : ∑ w ∈ Finset.univ.erase u₂, sz w = 1 := by
        have := hsum_sz
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₂), hsz2] at this
        omega
      have hcard_er : (Finset.univ.erase u₂).card = 1 := by
        have hle : (Finset.univ.erase u₂).card ≤ 1 := by
          have : ∑ w ∈ Finset.univ.erase u₂, 1 ≤ ∑ w ∈ Finset.univ.erase u₂, sz w :=
            Finset.sum_le_sum fun w _ => hsz_pos w
          simpa [hrem] using this
        have hge : 1 ≤ (Finset.univ.erase u₂).card := by
          have hU2 : 2 ≤ Fintype.card U := hv2
          rw [Finset.card_erase_of_mem (Finset.mem_univ u₂), Finset.card_univ]; omega
        omega
      obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hu₁_ne : u₁ ≠ u₂ := by
        have : u₁ ∈ Finset.univ.erase u₂ := by rw [hu₁_eq]; exact Finset.mem_singleton_self u₁
        exact (Finset.mem_erase.mp this).1
      have hsz1 : sz u₁ = 1 := by
        rw [hu₁_eq, Finset.sum_singleton] at hrem
        exact hrem
      have hL : ∑ u : U, c u * x u = (1 + a) * (a + 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₂), hu₁_eq, Finset.sum_singleton]
        simp only [c, x, hsz2, hsz1, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.sub_self,
          pow_zero, pow_one, mul_one]
        field_simp
        ring
      have hR : ∏ u : U, (x u - 1) = a * (a ^ 2 + a - 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₂), hu₁_eq, Finset.prod_singleton]
        simp only [x, hsz2, hsz1, Nat.sub_self, pow_zero, pow_one, mul_one]
        ring
      rw [hL, hR]
      nlinarith [sq_nonneg (a - 1)]
  have hdel_lt : ‖delSubtreePoly G v z‖ < ‖locSubtreePoly G v z‖ := by
    have hHc_y : ∑ u : U, c u * y u ≤ (1 + a) * ∏ u : U, (y u - 1) := by
      have := le_trans hHc hHc_bound
      rwa [div_le_iff₀ hPy_pos] at this
    calc ‖delSubtreePoly G v z‖
        ≤ ∑ u : U, c u * y u := hdel_le
      _ ≤ (1 + a) * ∏ u : U, (y u - 1) := hHc_y
      _ < ‖z‖ * ∏ u : U, (y u - 1) := mul_lt_mul_of_pos_right hz hPy_pos
      _ ≤ ‖locSubtreePoly G v z‖ := hloc_ge
  intro h0
  rw [subtreePoly_eq_loc_add_del G v z] at h0
  have hnorm : ‖locSubtreePoly G v z‖ = ‖delSubtreePoly G v z‖ := by
    have : locSubtreePoly G v z = -delSubtreePoly G v z := eq_neg_of_add_eq_zero_left h0
    rw [this, norm_neg]
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  classical
  dsimp only [wishpool_target_prop]
  intro V _ G hT hcard z hzero
  rw [subtreePoly_eq_target G z] at hzero
  by_contra hgt
  push_neg at hgt
  set n := Fintype.card V
  by_cases hn4 : n = 4
  · have hz' : 1 + (3 : ℝ) ^ (1 / (3 : ℝ)) < ‖z‖ := by
      have hm : ((n - 1 : ℕ) : ℝ) = 3 := by rw [hn4]; norm_num
      simpa [hm] using hgt
    exact case_n4 G hT hn4 z hz' hzero
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have hlt := (del_le_ratio n hcard hn4 z hgt n (by omega) le_rfl G hT rfl v).2 hcard
    set a : ℝ := ((n - 1 : ℕ) : ℝ) ^ (1 / ((n - 1 : ℕ) : ℝ))
    have ha_pow : a ^ (n - 1) = ((n - 1 : ℕ) : ℝ) := by
      have hmpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      rw [← Real.rpow_natCast a (n - 1), ← Real.rpow_mul (by positivity)]
      have : (1 / ((n - 1 : ℕ) : ℝ)) * ((n - 1 : ℕ) : ℝ) = 1 := one_div_mul_cancel hmpos.ne'
      rw [this, Real.rpow_one]
    have hratio1 : ((n - 1 : ℕ) : ℝ) / a ^ (n - 1) = 1 := by
      rw [ha_pow, div_self (by exact_mod_cast (by omega : n - 1 ≠ 0))]
    rw [hratio1, one_mul] at hlt
    rw [subtreePoly_eq_loc_add_del G v z] at hzero
    have hnorm : ‖locSubtreePoly G v z‖ = ‖delSubtreePoly G v z‖ := by
      have : locSubtreePoly G v z = -delSubtreePoly G v z := eq_neg_of_add_eq_zero_left hzero
      rw [this, norm_neg]
    linarith
