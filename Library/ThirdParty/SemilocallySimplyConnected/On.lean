/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Library.ThirdParty.SemilocallySimplyConnected.Basic
public import Library.ThirdParty.TubeNeighborhood

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. X is a topological space. X is semilocally simply connected at x if x has a neighbourhood U such that each loop at x with its image in U is homotopic in X, with fixed endpoints, to the constant path. X is semilocally simply connected on a set s if this holds at each point of s. A set U is path-homotopy-trivial if any two paths with the same endpoints and with their images in U are homotopic in X with fixed endpoints. The homotopy can leave U.

semilocallySimplyConnectedAt_iff. The neighbourhood U can be taken open: each neighbourhood contains an open set V with x in V, and a loop in V is a loop in U. The other direction is clear.
SemilocallySimplyConnectedOn.at and SemilocallySimplyConnectedOn.of_semilocallySimplyConnectedSpace. These are the definition at one point, and the fact that a space with the property at all points has it on each subset.

SemilocallySimplyConnectedAt.exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial. Let X be locally path-connected and semilocally simply connected at x. Take an open U as above and let V be the path component of x in U. V is open, because X is locally path-connected, and V is path-connected. Let p and q be two paths in V from a to b. Take a path alpha in U from x to a. The loop alpha, p, q reversed, alpha reversed is at x and lies in U, so it is homotopic to the constant path. Hence the loop p, q reversed at a is homotopic to the constant path, and p is homotopic to q.
exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial. This is the same for a space that is semilocally simply connected at each point.

Path.exists_isInTube_of_semilocallySimplyConnectedOn. Let X be locally path-connected and semilocally simply connected at each point of the image of a path gamma. Each point of the image has an open path-homotopy-trivial neighbourhood by the last results. The lemma on tubes in the file on tube neighbourhoods then gives a partition of the unit interval and a tube along it that contains gamma.

Path.isOpen_setOf_homotopic_of_semilocallySimplyConnectedOn. Let p be a path from x to y such that X is semilocally simply connected on the image of each path homotopic to p. Let q be homotopic to p. The path q is in a tube. The set of the paths from x to y in this tube is open in the compact-open topology, and each of them is homotopic to q, so to p. So the set of the paths homotopic to p is open.

Path.Homotopic.Quotient.discreteTopology_of_semilocallySimplyConnectedOn. The topology on the homotopy classes of the paths from x to y is the quotient topology. A single class is open if and only if the set of its paths is open, and the last result gives this. So the quotient is discrete. For a space that is semilocally simply connected at each point the hypothesis holds for all paths (Path.Homotopic.Quotient.discreteTopology).

=== STATEMENTS
-/

/-! CHANGED COPY (notice of Section 4 (b) of the Apache License 2.0). Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77, file TauCeti/AlgebraicTopology/SemilocallySimplyConnected/On.lean.
Changed here: import lines, and 6 declarations that this repository does not use are left out; the comment with the hand proof and the notices are added. The rest of the code is that of the source. -/

/-!
# Semilocally simple connectivity: characterizations and path-homotopy-trivial neighbourhoods

This file characterizes the based pointwise predicate `SemilocallySimplyConnectedAt x` from
`TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic` by open neighbourhoods, by the
triviality of the map on fundamental groups induced by the inclusion of a neighbourhood, and by
homotopy of paths with a common endpoint. It introduces `SemilocallySimplyConnectedOn`, and
shows that on a locally path-connected space the based condition yields open, path-connected,
`IsPathHomotopyTrivial` neighbourhoods, in which *all* loops, at every basepoint, are
null-homotopic in the ambient space (the unbased form, Brazas, Definition 2.2), which is what the
universal-cover construction consumes.

Combined with the tube neighbourhoods of `TauCeti.Topology.Homotopy.TubeNeighborhood`, this shows
that path-homotopy classes are open in the compact-open topology
(`Path.isOpen_setOf_homotopic`), so that `Path.Homotopic.Quotient x y` is discrete
(`Path.Homotopic.Quotient.discreteTopology`).

It is adapted from the Mathlib drafts
[#31449](https://github.com/leanprover-community/mathlib4/pull/31449),
[#31576](https://github.com/leanprover-community/mathlib4/pull/31576), and
[#38292](https://github.com/leanprover-community/mathlib4/pull/38292) by Kim Morrison, for
Stage 0.1 of the `TauCetiRoadmap/UniversalCovers` roadmap, following the earlier Tau Ceti
work in [#42](https://github.com/TauCetiProject/TauCeti/pull/42).
-/

noncomputable section

open Filter Set Topology TauCeti

variable {X : Type*} [TopologicalSpace X]

/-! ### SemilocallySimplyConnectedAt -/

/-- Characterization of `SemilocallySimplyConnectedAt x` by open neighbourhoods whose loops
based at `x` are null-homotopic in the ambient space. -/
public theorem semilocallySimplyConnectedAt_iff {x : X} :
    SemilocallySimplyConnectedAt x ↔
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ γ : Path x x, range γ ⊆ U → γ.Homotopic (Path.refl x) := by
  constructor
  · intro h
    obtain ⟨U, hU, hU_loops⟩ := semilocallySimplyConnectedAt_def.mp h
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
    exact ⟨V, hV_open, hxV, fun γ hγ ↦ hU_loops γ (hγ.trans hVU)⟩
  · rintro ⟨U, hU_open, hxU, hU_loops⟩
    exact semilocallySimplyConnectedAt_def.mpr ⟨U, hU_open.mem_nhds hxU, hU_loops⟩

/-! ### SemilocallySimplyConnectedOn -/

variable {s t : Set X} {x : X}

/-- A space is semilocally simply connected on `s` if it is semilocally simply connected
at every point of `s`. -/
public def SemilocallySimplyConnectedOn (s : Set X) : Prop :=
  ∀ x ∈ s, SemilocallySimplyConnectedAt x

/-- Extract the pointwise `SemilocallySimplyConnectedAt x` statement from
`SemilocallySimplyConnectedOn s` and `x ∈ s`. -/
public theorem SemilocallySimplyConnectedOn.at (h : SemilocallySimplyConnectedOn s) (hx : x ∈ s) :
    SemilocallySimplyConnectedAt x :=
  h x hx

/-- A semilocally simply connected space is semilocally simply connected on every subset. -/
public theorem SemilocallySimplyConnectedOn.of_semilocallySimplyConnectedSpace
    [SemilocallySimplyConnectedSpace X] (s : Set X) :
    SemilocallySimplyConnectedOn s :=
  fun x _ ↦ SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt x

/-! ### Path-homotopy-trivial neighbourhoods -/

/-- In a locally path-connected space, a point at which the space is semilocally simply
connected has an open, path-connected, path-homotopy-trivial neighbourhood, as needed in the
construction of the universal cover. -/
public theorem SemilocallySimplyConnectedAt.exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial
    [LocallyPathConnectedSpace X] {x : X} (h : SemilocallySimplyConnectedAt x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧ IsPathHomotopyTrivial U := by
  obtain ⟨U, hU_open, hxU, hU_loops⟩ := semilocallySimplyConnectedAt_iff.mp h
  refine ⟨pathComponentIn U x, hU_open.pathComponentIn x, mem_pathComponentIn_self hxU,
    isPathConnected_pathComponentIn hxU, isPathHomotopyTrivial_def.mpr fun a b p q hp hq ↦ ?_⟩
  refine Path.Homotopic.of_trans_symm ?_
  -- Conjugate the loop `p.trans q.symm` at `a` back to `x` along a path `α` in the component.
  obtain ⟨α, hα⟩ : JoinedIn U x a := hp ⟨0, p.source⟩
  refine Path.Homotopic.of_conj_nullhomotopic
    (hU_loops ((α.trans (p.trans q.symm)).trans α.symm) ?_)
  simp only [Path.trans_range, Path.symm_range, union_subset_iff]
  exact ⟨⟨range_subset_iff.mpr hα, hp.trans pathComponentIn_subset,
    hq.trans pathComponentIn_subset⟩, range_subset_iff.mpr hα⟩

/-- In a locally path-connected semilocally simply connected space, every point has an open,
path-connected, path-homotopy-trivial neighbourhood. -/
public theorem exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial
    [SemilocallySimplyConnectedSpace X] [LocallyPathConnectedSpace X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧ IsPathHomotopyTrivial U :=
  SemilocallySimplyConnectedAt.exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial
    (SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt x)

/-! ### Discreteness of path-homotopy quotients -/

-- Ported from https://github.com/leanprover-community/mathlib4/pull/44184, stated here under the
-- weaker hypothesis of semilocal simple connectivity along the paths involved.

/-- In a locally path-connected space, a path along whose range the space is semilocally simply
connected lies in a tube. -/
public theorem Path.exists_isInTube_of_semilocallySimplyConnectedOn [LocallyPathConnectedSpace X]
    {x y : X} (γ : Path x y) (hγ : SemilocallySimplyConnectedOn (range γ)) :
    ∃ (n : ℕ) (part : unitInterval.Partition n) (T : Path.Tube X n), Path.IsInTube γ part T :=
  γ.exists_isInTube fun _ hz ↦ by
    obtain ⟨U, hU, hzU, -, hU_triv⟩ :=
      (hγ.at hz).exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial
    exact ⟨U, hU, hzU, hU_triv⟩

/-- In a locally path-connected space, if semilocal simple connectivity holds along every path
homotopic to `p`, then the set of paths homotopic to `p` is open in the compact-open topology. -/
public theorem Path.isOpen_setOf_homotopic_of_semilocallySimplyConnectedOn
    [LocallyPathConnectedSpace X] {x y : X} (p : Path x y)
    (hslsc : ∀ q : Path x y, q.Homotopic p → SemilocallySimplyConnectedOn (range q)) :
    IsOpen {p' : Path x y | p'.Homotopic p} := by
  refine isOpen_iff_forall_mem_open.mpr fun q hq ↦ ?_
  obtain ⟨n, part, T, hq_tube⟩ := q.exists_isInTube_of_semilocallySimplyConnectedOn (hslsc q hq)
  exact ⟨{q' | Path.IsInTube q' part T}, fun q' hq' ↦ (hq'.homotopic hq_tube).trans hq,
    T.isOpen_setOf_isInTube_path part x y, hq_tube⟩

/-- In a locally path-connected space, if semilocal simple connectivity holds along every path
from `x` to `y`, the quotient of these paths by homotopy is discrete. -/
public theorem Path.Homotopic.Quotient.discreteTopology_of_semilocallySimplyConnectedOn
    [LocallyPathConnectedSpace X] {x y : X}
    (hslsc : ∀ p : Path x y, SemilocallySimplyConnectedOn (range p)) :
    DiscreteTopology (Path.Homotopic.Quotient x y) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  induction a using Quotient.inductionOn with
  | h p =>
    rw [Path.Homotopic.Quotient.isOpen_iff_preimage_mk]
    convert p.isOpen_setOf_homotopic_of_semilocallySimplyConnectedOn (fun q _ ↦ hslsc q) using 1
    exact Set.ext fun _ ↦ Path.Homotopic.Quotient.eq

/-- In a semilocally simply connected, locally path-connected space, the quotient of paths by
homotopy is discrete. -/
public instance (priority := 100) Path.Homotopic.Quotient.discreteTopology
    [SemilocallySimplyConnectedSpace X] [LocallyPathConnectedSpace X] {x y : X} :
    DiscreteTopology (Path.Homotopic.Quotient x y) :=
  discreteTopology_of_semilocallySimplyConnectedOn fun p ↦
    .of_semilocallySimplyConnectedSpace (range p)

end

/- Notice of Section 4 (b) of the Apache License 2.0: this file was changed. The source file and the change are named above.
Library: NEW: Path.isOpen_setOf_homotopic, Path.Homotopic.Quotient.discreteTopology
-/
