From HighSchoolGeometry Require Export isocele.
From HighSchoolGeometry Require Export cercle.
From HighSchoolGeometry Require Export angles_vecteurs.

Set Implicit Arguments.
Unset Strict Implicit.
(* somme_triangle *)

(* angles_orthogonal to prove orthogonality *)
Theorem thales:
  forall O A B C: PO,
      A <> O /\
      B <> O /\
      C <> O /\
      A <> B /\
      A <> C /\
      B <> C /\
      circonscrit O A B C /\
      milieu B C = O ->
      orthogonal (vec A B) (vec A C).
 Proof.
  intros.
  destruct H, H0, H1, H2, H3, H4, H5, H5.
  apply (isocele_angles_base (A:=O) (B:=A) (C:=B)) in H5; auto.
  apply (isocele_angles_base (A:=O) (B:=A) (C:=C)) in H7; auto.
  assert (Z:=somme_triangle (A:=A) (B:=B) (C:=C)).
  rewrite <- (Chasles (A:=A) (B:=B) (C:=A) (D:=O) (E:=A) (F:=C)) in *; auto.
  replace (cons_AV (vec B C) (vec B A)) with (cons_AV (vec B O) (vec B A)) in Z.
  replace (cons_AV (vec C A) (vec C B)) with (cons_AV (vec C A) (vec C O)) in Z.
  replace (cons_AV (vec B O) (vec B A)) with (cons_AV (vec A B) (vec A O)) in Z.
  replace (cons_AV (vec C O) (vec C A)) with (cons_AV (vec A C) (vec A O)) in Z.
  replace (plus (cons_AV (vec A B) (vec A O)) (cons_AV (vec A O) (vec A C))) with (cons_AV (vec A B) (vec A C)) in *.
  replace (cons_AV (vec C A) (vec C O)) with (cons_AV (vec A O) (vec A C)) in Z.
  rewrite  -> (Chasles (A:=A) (B:=B) (C:=A) (D:=O) (E:=A) (F:=C)) in Z; auto.
  replace (plus (cons_AV (vec A B) (vec A C)) (cons_AV (vec A B) (vec A C))) with (double_AV (cons_AV (vec A B) (vec A C))) in Z.
  apply (angles_orthogonal (A:=A) (B:=B) (C:=A) (D:=C)) in Z; auto.
  unfold double_AV.
  reflexivity.
  assert (Y:= (permute_angles (A:=A) (B:=C) (C:=A) (D:=O) (E:=C) (F:=O) (G:=C) (I:=A))).
  apply Y; auto.
  symmetry.
  apply (Chasles (A:=A) (B:=B) (C:=A) (D:=O) (E:=A) (F:=C)); auto.
  symmetry.
  apply (angles_milieu2 (I:=O)); auto.
  symmetry.
  apply (angles_milieu (I:=O)); auto.
Qed.
