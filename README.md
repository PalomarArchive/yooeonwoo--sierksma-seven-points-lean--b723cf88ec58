# Sierksma's conjecture for seven points in the plane

Every configuration of seven labelled points in the real plane has at least four unordered partitions into three nonempty blocks whose convex hulls share a point. Distinct labels may have identical coordinates. This formalizes the main theorem of Pablo Soberón's paper and its specialization to a seven-element set. [Soberón, arXiv:2604.18485](https://arxiv.org/abs/2604.18485)

| Declaration in `SierksmaSevenPoints` | Statement |
| --- | --- |
| `sierksma_seven_points` | For every `x : Fin 7 → (Fin 2 → ℝ)`, at least four distinct unordered partitions are Tverberg partitions of `x`. |
| `sierksma_seven_points_set` | The same bound holds when the seven labels enumerate a finite set of cardinality seven. |

The predicate `IsTverbergPartition` uses Mathlib's `convexHull ℝ`. Each block is a finite set of labels and each partition is a finite set of blocks, so permuting the blocks gives the same partition.

## Proof

The Lean proof uses a finite calculation with oriented areas. This gives an alternative to Soberón's four cases based on Tukey depth. Stephan Hell first proved the bound in 2008. The existence theorem that introduced these partitions is due to Helge Tverberg. [Hell (2008)](https://doi.org/10.1016/j.jcta.2008.02.007) · [Tverberg (1966)](https://doi.org/10.1112/jlms/s1-41.1.123)

1. **Geometric witnesses.** Three positive oriented subtriangle areas give positive barycentric coordinates. For a crossing of two segments, a determinant of three lines determines which side of a triangle edge contains the crossing. These tests produce explicit witnesses of the two forms used in the paper, with block sizes `3+3+1` and `3+2+2`. See [Geometry.lean](SierksmaSevenPoints/Geometry.lean).
2. **Finite cases.** Choose a leftmost point and sort the other six rays by slope. Fifteen oriented areas then have fixed positive sign. The proof branches on the other twenty signs. Four-point area identities eliminate inconsistent branches. Of the 908 sign patterns left by these identities, 242 receive direct proofs and the others reduce to them by explicit relabelling. For unresolved crossings the proof compares intersection parameters along the same segment. Every surviving branch exhibits four distinct partitions. See [Normalize.lean](SierksmaSevenPoints/Normalize.lean), [SignRules.lean](SierksmaSevenPoints/SignRules.lean) and the [case proofs](SierksmaSevenPoints/Cases/Exhaustion.lean).
3. **Arbitrary configurations.** Nonzero polynomial tests can be satisfied on a dense set of configurations. For each fixed partition, take one simplex of barycentric weights per block. The condition that all weighted points agree is closed. Projecting away the compact product of simplices preserves closedness. The configurations with at least four partitions form a finite union of such closed intersections, so the bound passes to every configuration. See [Generic.lean](SierksmaSevenPoints/Generic.lean) and [Limit.lean](SierksmaSevenPoints/Limit.lean).

The generated case modules are ordinary Lean source. The optional [generator](scripts/generate-cases.py) reproduces them using the Python standard library. Lake builds directly from the checked-in proof terms. Every sign split, permutation and partition witness is checked by the Lean kernel.

## Local verification

The project targets Lean and Mathlib `v4.35.0-rc2`. The comparator compares two theorem declarations and four definitions. The challenge contains the two statement placeholders required by the registry.

```sh
lake build
printf '%s\n' 'module' 'import Solution' \
  '#print axioms SierksmaSevenPoints.sierksma_seven_points' \
  '#print axioms SierksmaSevenPoints.sierksma_seven_points_set' | lake env lean --stdin
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake env leanchecker Solution
```

## License

Apache-2.0. Maintained by Eonwoo Yoo (yooeonwoo).

