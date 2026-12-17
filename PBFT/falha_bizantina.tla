---- MODULE falha_bizantina ----
EXTENDS Naturals, FiniteSets
CONSTANT 
    K, \* Número de nós tolerados 
    VALORES  \* Conjunto de valores de requisições possíveis 

Nos == 0..(3*K)
N == (3*K + 1)
Primary(v) == v % N
nos_honestos == 0..(2*K)
bizantinos == ((2*K+1)..(3*K)) 

\* Fases: pre-prepare, prepare, commit, decidir
(* --algorithm falha_bizantina 

variables
   mensagens = {},
   commit = [n \in Nos |-> "nenhum"],
   view \in Nos;  \* TLC testa todos os primários possíveis (honesto ou bizantino)

define
    Consenso == \A n1, n2 \in nos_honestos: commit[n1] # "nenhum" /\ commit[n2] # "nenhum" => commit[n1] = commit[n2]
    QtdMensagens(t, v) ==  Cardinality({m \in mensagens: m.tipo = t /\ m.valor = v})
end define;
   
process Honesto \in nos_honestos
variables preparado = "nenhum";  \* valor que este nó preparou
begin
    Pre_prepare: 
        if self = Primary(view) then 
            with v \in VALORES do
                mensagens := mensagens \union {[tipo |-> "PRE_PREPARE", origem |-> self, valor |-> v]};
            end with;
        else
            skip
        end if;

        Prepara:
            with v \in VALORES do
                await [tipo |-> "PRE_PREPARE", origem |-> Primary(view), valor |-> v ] \in mensagens;
                mensagens := mensagens \union {[tipo |-> "PREPARE", origem |-> self, valor |-> v]};
                preparado := v;
            end with;

        Commit:
            \* Só faz commit do valor que o próprio nó preparou (predicado prepared do PBFT)
            await QtdMensagens("PREPARE", preparado) >= 2*K + 1;
            mensagens := mensagens \union {[tipo |-> "COMMIT", origem |-> self, valor |-> preparado]};
        
        Decidir:
            with v \in VALORES do
                await QtdMensagens("COMMIT", v) >= 2*K + 1;
                commit[self] := v;
            end with;
            
end process;

process Bizantino \in bizantinos
begin 
    Ataque: 
        while TRUE do
            with t \in {"PRE_PREPARE","PREPARE", "COMMIT"}, v \in VALORES do 
                mensagens := mensagens \union {[tipo |-> t, origem |-> self, valor |-> v]};
            end with;
        end while;

end process;



end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "ac6071f8" /\ chksum(tla) = "b2755784")
VARIABLES pc, mensagens, commit, view

(* define statement *)
Consenso == \A n1, n2 \in nos_honestos: commit[n1] # "nenhum" /\ commit[n2] # "nenhum" => commit[n1] = commit[n2]
QtdMensagens(t, v) ==  Cardinality({m \in mensagens: m.tipo = t /\ m.valor = v})

VARIABLE preparado

vars == << pc, mensagens, commit, view, preparado >>

ProcSet == (nos_honestos) \cup (bizantinos)

Init == (* Global variables *)
        /\ mensagens = {}
        /\ commit = [n \in Nos |-> "nenhum"]
        /\ view \in Nos
        (* Process Honesto *)
        /\ preparado = [self \in nos_honestos |-> "nenhum"]
        /\ pc = [self \in ProcSet |-> CASE self \in nos_honestos -> "Pre_prepare"
                                        [] self \in bizantinos -> "Ataque"]

Pre_prepare(self) == /\ pc[self] = "Pre_prepare"
                     /\ IF self = Primary(view)
                           THEN /\ \E v \in VALORES:
                                     mensagens' = (mensagens \union {[tipo |-> "PRE_PREPARE", origem |-> self, valor |-> v]})
                           ELSE /\ TRUE
                                /\ UNCHANGED mensagens
                     /\ pc' = [pc EXCEPT ![self] = "Prepara"]
                     /\ UNCHANGED << commit, view, preparado >>

Prepara(self) == /\ pc[self] = "Prepara"
                 /\ \E v \in VALORES:
                      /\ [tipo |-> "PRE_PREPARE", origem |-> Primary(view), valor |-> v ] \in mensagens
                      /\ mensagens' = (mensagens \union {[tipo |-> "PREPARE", origem |-> self, valor |-> v]})
                      /\ preparado' = [preparado EXCEPT ![self] = v]
                 /\ pc' = [pc EXCEPT ![self] = "Commit"]
                 /\ UNCHANGED << commit, view >>

Commit(self) == /\ pc[self] = "Commit"
                /\ QtdMensagens("PREPARE", preparado[self]) >= 2*K + 1
                /\ mensagens' = (mensagens \union {[tipo |-> "COMMIT", origem |-> self, valor |-> preparado[self]]})
                /\ pc' = [pc EXCEPT ![self] = "Decidir"]
                /\ UNCHANGED << commit, view, preparado >>

Decidir(self) == /\ pc[self] = "Decidir"
                 /\ \E v \in VALORES:
                      /\ QtdMensagens("COMMIT", v) >= 2*K + 1
                      /\ commit' = [commit EXCEPT ![self] = v]
                 /\ pc' = [pc EXCEPT ![self] = "Done"]
                 /\ UNCHANGED << mensagens, view, preparado >>

Honesto(self) == Pre_prepare(self) \/ Prepara(self) \/ Commit(self)
                    \/ Decidir(self)

Ataque(self) == /\ pc[self] = "Ataque"
                /\ \E t \in {"PRE_PREPARE","PREPARE", "COMMIT"}:
                     \E v \in VALORES:
                       mensagens' = (mensagens \union {[tipo |-> t, origem |-> self, valor |-> v]})
                /\ pc' = [pc EXCEPT ![self] = "Ataque"]
                /\ UNCHANGED << commit, view, preparado >>

Bizantino(self) == Ataque(self)

Next == (\E self \in nos_honestos: Honesto(self))
           \/ (\E self \in bizantinos: Bizantino(self))

Spec == Init /\ [][Next]_vars

\* END TRANSLATION 

====
