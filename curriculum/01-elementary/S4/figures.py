"""Re-render the twenty mathematical illustrations in both formats."""
def figures():
    from artA import artA
    from artB import artB
    from artC import artC
    from artD import artD
    artA()
    artB()
    artC()
    artD()

if __name__ == '__main__':
    figures()
