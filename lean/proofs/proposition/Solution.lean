-- trureturing-ref: bf60f05f80caedc58ddd28a2145dc228d46ae2b1
import Target
import D5.S3.Algebra.SmithSedenionRigidityRefutation

open scoped BigOperators
open SmithSedenion

private def toUpstream (a : Octonion) : Octonion :=
  ![a 0, a 1, a 2, a 4, a 3, a 7, a 5, -a 6]

private def fromUpstream (a : Octonion) : Octonion :=
  ![a 0, a 1, a 2, a 4, a 3, a 6, -a 7, a 5]

private def transportedMul (a b : Octonion) : Octonion :=
  fromUpstream (D5.S3.VertexAlgebra.MonsterTwistedOctonionNorm.mul (toUpstream a) (toUpstream b))

private theorem octonionMul_eq_transported : octonionMul = transportedMul := by
  funext a b k
  fin_cases k <;>
    simp [octonionMul, positiveTriples, fanoLines, transportedMul, toUpstream, fromUpstream,
      D5.S3.VertexAlgebra.MonsterTwistedOctonionNorm.mul, Fin.sum_univ_succ] <;> ring

private theorem upstream_claim_of_rigidity (h : Rigidity transportedMul) :
    D5.S3.Algebra.SmithSedenionRigidityRefutation.claim := by
  intro n hn xs hxs
  have htarget := h n hn xs hxs
  change _ ↔ AssociativeOn (doubleMul transportedMul) _
  convert htarget using 2
  · apply congrArg euclideanNorm
    -- The finite sum and weight agree. Compare evaluations by tree induction.
    conv =>
      lhs
      whnf
    unfold average
    refine congrArg (fun s : Sedenion => (catalan (n - 1) : ℝ)⁻¹ • s) ?_
    apply Finset.sum_congr rfl
    rintro ⟨t, ht⟩ hmem
    clear hmem
    dsimp only [Subtype.coe_mk]
    generalize (fun i : Fin t.numLeaves =>
      xs (Fin.cast ((mem_trees_iff_leaves hn t).mp ht) i)) = ys
    clear ht htarget hxs xs hn n
    induction t with
    | nil => rfl
    | node _ l r ihl ihr =>
      change doubleMul transportedMul _ _ = doubleMul transportedMul _ _
      rw [ihl, ihr]
  · rfl
  -- Both infima range over the same real submodules.
  · exact le_antisymm
      (le_iInf fun A => by
        rcases A with ⟨A, hRange, hOne, hMul⟩
        refine iInf_le_of_le ⟨?_, ?_⟩ ?_
        · constructor
          · exact hOne
          · exact hMul
        · exact hRange
        · exact le_rfl)
      (le_iInf fun A => by
        rcases A with ⟨⟨A, hOne, hMul⟩, hRange⟩
        exact iInf_le_of_le ⟨A, hRange, hOne, hMul⟩ le_rfl)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Algebra.SmithSedenionRigidityRefutation.result
  apply upstream_claim_of_rigidity
  simpa only [wishpool_target_prop, octonionMul_eq_transported] using h
